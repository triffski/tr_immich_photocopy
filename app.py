#!/usr/bin/env python3
"""
PhotoCopy (tr-photocopy) - web app: point it at a folder on a NAS, see which photos/videos
are not in your Immich account (with previews), then copy them to a folder, upload them to
Immich, or move the ones already in Immich to the share's recycle bin.

Matching is SHA-1 vs the checksum of every live asset owned by the API key's account (the same
hash Immich uses for its own duplicate check), read straight from Postgres.

Never overwrites. "Delete" moves to the share's #recycle (recoverable in UGOS), only for files
whose bytes are confirmed in Immich at that moment, and never inside a folder Immich reads.

Env (normally from .env next to the compose file):
  PGHOST / PGUSER / PGPASSWORD / PGDATABASE   Immich Postgres
  IMMICH_URL       default http://immich_server:2283
  IMMICH_KEY_<NAME>  one per immich account, e.g. IMMICH_KEY_Main, IMMICH_KEY_Family - picked in the page
                   (asset.upload, asset.read, asset.view, user.read, tag.create, tag.asset; album.create +
                   albumAsset.create for folder -> album; asset.view lets Upgrade compare against immich's thumbnails)
  IMMICH_DEFAULT   name selected at startup, default the first account that can upload
  IMMICH_NO_UPLOAD comma list of NAMEs that can match but never upload / upgrade (external-library accounts)
  IMMICH_API_KEY / IMMICH_API_KEY_FILE   single-key fallback, shown as MAIN
  ALLOWED_ROOTS    comma list - scans, browsing, copies, moves, deletes must sit under one, default /volume1
                   (ALLOWED_ROOT still read)
  BLOCKED_DEST     comma list of destination prefixes refused, default /volume1/appdata
  LIBRARY_PATHS    paths Immich reads - never moved or deleted from
                   default /volume1/appdata/immich
  CACHE_DIR        thumbnail cache, default /cache
  PORT             default 8791
  CHECKSUMS_FILE   hex SHA-1 list used instead of Postgres (testing)
"""
import errno, csv, datetime, math, re, hashlib, io, json, os, shutil, subprocess, threading, time, traceback, uuid
import urllib.error, urllib.request
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

from PIL import Image, ImageChops, ImageOps
Image.MAX_IMAGE_PIXELS = None  # local trusted files; panoramas trip the decompression-bomb guard
try:
    import pillow_heif
    pillow_heif.register_heif_opener()
except ImportError:
    pass

IMAGE = {".jpg", ".jpeg", ".heic", ".heif", ".png", ".gif", ".webp", ".tif", ".tiff", ".bmp"}
RAW = {".dng", ".cr2", ".cr3", ".nef", ".arw", ".orf", ".rw2", ".raf", ".srw", ".pef"}
VIDEO = {".mp4", ".mov", ".m4v", ".avi", ".mts", ".m2ts", ".3gp", ".mkv", ".webm"}
MEDIA = IMAGE | RAW | VIDEO
SKIP_DIRS = {"#recycle", "@eaDir", ".sync", ".stversions", ".stfolder", "__MACOSX", ".Spotlight-V100", ".fseventsd"}

def _paths(v):
    return [os.path.realpath(p.strip()) for p in v.split(",") if p.strip()]


ROOTS = _paths(os.environ.get("ALLOWED_ROOTS") or os.environ.get("ALLOWED_ROOT") or "/volume1")
BLOCKED_DEST = _paths(os.environ.get("BLOCKED_DEST", "/volume1/appdata"))
LIBRARY_PATHS = _paths(os.environ.get("LIBRARY_PATHS", "/volume1/appdata/immich"))
IMMICH_URL = os.environ.get("IMMICH_URL", "http://immich_server:2283").rstrip("/")


def _keys():
    """{NAME: key} in .env order; IMMICH_API_KEY(_FILE) is the single-key fallback."""
    keys = {k[len("IMMICH_KEY_"):]: v.strip() for k, v in os.environ.items()
            if k.startswith("IMMICH_KEY_") and k != "IMMICH_KEY_FILE" and v.strip()}
    if keys:
        return keys
    k = os.environ.get("IMMICH_API_KEY", "").strip()
    f = os.environ.get("IMMICH_API_KEY_FILE", "")
    if not k and f and os.path.isfile(f):
        for line in open(f):
            line = line.strip()
            if line and not line.startswith("#"):
                k = line.split("=", 1)[1].strip() if line.startswith("IMMICH_API_KEY=") else line
                break
    return {"MAIN": k} if k else {}


KEYS = _keys()
def _name(n):
    """Account name as written in .env, matched case-insensitively."""
    return next((k for k in KEYS if k.lower() == (n or "").strip().lower()), "")


NO_UPLOAD = {_name(n) for n in os.environ.get("IMMICH_NO_UPLOAD", "").split(",") if _name(n)}
_active_file = Path(os.environ.get("CACHE_DIR", "/cache")) / "account.txt"
try:
    _saved = _active_file.read_text().strip()
except OSError:
    _saved = ""
# Dropdown order: accounts that can upload first, then the match-only ones, each A-Z
KEYS = dict(sorted(KEYS.items(), key=lambda kv: (kv[0] in NO_UPLOAD, kv[0].lower())))
# Docker hands env vars over alphabetically, so "first" means nothing - fall back to the first account that can upload
ACTIVE = (_name(_saved) or _name(os.environ.get("IMMICH_DEFAULT"))
          or next((k for k in KEYS if k not in NO_UPLOAD), "") or next(iter(KEYS), ""))
if os.environ.get("IMMICH_DEFAULT") and not _name(os.environ.get("IMMICH_DEFAULT")):
    print(f"IMMICH_DEFAULT={os.environ['IMMICH_DEFAULT']} matches no IMMICH_KEY_<name> ({', '.join(KEYS)})", flush=True)


def root_of(p):
    """The allowed root a path sits under, else None."""
    for root in ROOTS:
        if under(p, root):
            return root
    return None


def can_upload():
    return bool(ACTIVE) and ACTIVE not in NO_UPLOAD
CACHE = Path(os.environ.get("CACHE_DIR", "/cache"))
PORT = int(os.environ.get("PORT", "8791"))
THUMB = 320

state_lock = threading.Lock()
state = {"running": False, "phase": "idle", "done": 0, "total": 0, "root": "", "error": "",
         "items": [], "account": "", "started": 0, "finished": 0,
         "partial": [],  # results so far while a scan runs - append-only, the page fetches what's new
         "cur": "",      # file (or folder) being worked on, for the progress bar
         "bytes": 0,     # bytes hashed so far, for the speed graph
         "owner": "", "beat": 0}  # local scan: the browser that runs it, and when it last reported
known = {}  # path -> sha1 for the current scan


def under(path, root):
    path = os.path.realpath(path)
    return path == root or path.startswith(root.rstrip("/") + "/")


def set_progress(**kw):
    with state_lock:
        state.update(kw)


# ---------- Immich ----------

def api(method, path, body=None, headers=None, key=None):
    key = key or KEYS.get(ACTIVE, "")
    if not key:
        raise RuntimeError("No immich API key set")
    h = {"x-api-key": key, "Accept": "application/json"}
    h.update(headers or {})
    r = urllib.request.Request(IMMICH_URL + path, data=body, method=method, headers=h)
    try:
        with urllib.request.urlopen(r, timeout=600) as resp:
            return resp.status, json.loads(resp.read() or b"{}")
    except urllib.error.HTTPError as e:
        return e.code, json.loads(e.read() or b"{}")


def me(key=None):
    code, j = api("GET", "/api/users/me", key=key)
    if code != 200:
        raise RuntimeError(f"immich /users/me failed ({code}): {j.get('message', j)}")
    return j["id"], (j.get("name") or "").strip() or j.get("email", "")


TWIN_KEYS = ("id", "size", "dt", "model", "lens", "iso", "f", "exp", "fl", "lat", "lon", "w", "h")


def immich_names(owner_id):
    """{lower original filename: [twin dict]} for the owner's live assets. A twin carries the metadata
    the upgrade checks compare: local capture time, camera, lens, exposure, GPS, dimensions."""
    f = os.environ.get("NAMES_FILE")  # testing: lines "name<TAB>id<TAB>size[<TAB>dt<TAB>model...]"
    out = {}
    if f:
        for l in open(f):
            parts = l.rstrip("\n").split("\t")
            out.setdefault(parts[0].lower(), []).append(dict(_twin([parts[1], parts[2], *parts[3:]]), name=parts[0]))
        return out
    full = ("to_char(a.\"localDateTime\", 'YYYY-MM-DD HH24:MI:SS'), coalesce(e.model, ''), coalesce(e.\"lensModel\", ''), "
            "coalesce(e.iso::text, ''), coalesce(e.\"fNumber\"::text, ''), coalesce(e.\"exposureTime\", ''), "
            "coalesce(e.\"focalLength\"::text, ''), coalesce(e.latitude::text, ''), coalesce(e.longitude::text, ''), "
            "coalesce(e.\"exifImageWidth\"::text, ''), coalesce(e.\"exifImageHeight\"::text, '')")
    last = ""
    for asset, exif, extra in (("asset", "asset_exif", full), ("assets", "exif", full), ("asset", "asset_exif", ""), ("assets", "exif", "")):
        sql = (f"select a.id, a.\"originalFileName\", coalesce(e.\"fileSizeInByte\", 0){', ' + extra if extra else ''} from {asset} a "
               f"left join {exif} e on e.\"assetId\" = a.id "
               f"where a.\"deletedAt\" is null and a.\"ownerId\" = '{owner_id}'")
        r = subprocess.run(["psql", "-At", "-F", "\t", "-c", sql], capture_output=True, text=True)
        if r.returncode == 0:
            for l in r.stdout.splitlines():
                parts = l.split("\t")
                if len(parts) >= 3:
                    out.setdefault(parts[1].lower(), []).append(dict(_twin([parts[0], parts[2], *parts[3:]]), name=parts[1]))
            if not extra:
                print("immich metadata columns not found - upgrade checks limited to the picture check", flush=True)
            return out
        last = r.stderr.strip()
    raise RuntimeError(f"immich Postgres name query failed: {last}")


def _num(v):
    try:
        if v in (None, ""):
            return None
        if isinstance(v, str) and "/" in v:  # immich stores exposure as "1/200"
            a, b = v.split("/", 1)
            return float(a) / float(b)
        return float(v)
    except (ValueError, ZeroDivisionError):
        return None


def _twin(parts):
    t = dict(zip(TWIN_KEYS, parts + [""] * (len(TWIN_KEYS) - len(parts))))
    t["size"] = int(t["size"] or 0)
    for k in ("iso", "f", "exp", "fl", "lat", "lon", "w", "h"):
        t[k] = _num(t[k])
    return t


def immich_index(owner_id):
    """(file checksums, {(lower filename, size)} of assets whose checksum isn't a file hash).
    immich can store a hash of the file's path instead of its bytes (checksumAlgorithm sha1-path - e.g.
    external libraries); those can't be matched by SHA-1, so they match on filename + file size instead."""
    f = os.environ.get("CHECKSUMS_FILE")
    if f:
        loose = set()
        lf = os.environ.get("LOOSE_FILE")  # testing: lines "name<TAB>size"
        if lf:
            for l in open(lf):
                n, z = l.rstrip("\n").split("\t")
                loose.add((n.lower(), int(z)))
        return {l.strip().lower() for l in open(f) if l.strip()}, loose
    sql = ("select encode(a.checksum, 'hex'), a.\"checksumAlgorithm\", lower(a.\"originalFileName\"), "
           "coalesce(e.\"fileSizeInByte\", 0) from asset a left join asset_exif e on e.\"assetId\" = a.id "
           f"where a.\"deletedAt\" is null and a.\"ownerId\" = '{owner_id}'")
    r = subprocess.run(["psql", "-At", "-F", "\t", "-c", sql], capture_output=True, text=True)
    if r.returncode == 0:
        have, loose = set(), set()
        for l in r.stdout.splitlines():
            parts = l.split("\t")
            if len(parts) < 4:
                continue
            if "path" in parts[1].lower():
                loose.add((parts[2], int(parts[3] or 0)))
            elif parts[0]:
                have.add(parts[0])
        return have, loose
    last = ""
    for table in ("asset", "assets"):  # older immich: no checksumAlgorithm column, and the plural table name
        sql = (f"select encode(checksum, 'hex') from {table} "
               f"where \"deletedAt\" is null and \"ownerId\" = '{owner_id}'")
        r = subprocess.run(["psql", "-At", "-c", sql], capture_output=True, text=True)
        if r.returncode == 0:
            return {l.strip() for l in r.stdout.splitlines() if l.strip()}, set()
        last = r.stderr.strip()
    raise RuntimeError(f"immich Postgres query failed: {last}")


def immich_checksums(owner_id):
    return immich_index(owner_id)[0]


key_state = {}  # NAME -> {"ok", "msg", "at"}


def check_key(name=None):
    """Validate keys against Immich (all at startup), so the page can say so before any scan."""
    for n in ([name] if name else KEYS):
        st = key_state.setdefault(n, {"ok": False, "msg": "", "at": 0})
        st["at"] = time.time()
        try:
            _, who = me(KEYS[n])
            st.update(ok=True, msg=who)
        except Exception as e:
            st.update(ok=False, msg=f"key rejected: {e}")
    if ACTIVE in key_state and key_state[ACTIVE]["ok"]:
        set_progress(account=key_state[ACTIVE]["msg"])


def account():
    if os.environ.get("CHECKSUMS_FILE"):
        return "test", "test"
    return me()


def upload(p):
    st = os.stat(p)
    when = datetime.datetime.fromtimestamp(st.st_mtime, datetime.timezone.utc).isoformat()
    boundary = uuid.uuid4().hex
    fields = {"deviceAssetId": f"photocopy-{os.path.basename(p)}-{st.st_size}-{int(st.st_mtime)}",
              "deviceId": "photocopy", "fileCreatedAt": when, "fileModifiedAt": when,
              "isFavorite": "false"}
    parts = []
    for k, v in fields.items():
        parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{k}\"\r\n\r\n{v}\r\n".encode())
    name = os.path.basename(p).replace('"', "_")
    parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"assetData\"; filename=\"{name}\"\r\n"
                 f"Content-Type: application/octet-stream\r\n\r\n".encode())
    parts.append(Path(p).read_bytes())
    parts.append(f"\r\n--{boundary}--\r\n".encode())
    code, j = api("POST", "/api/assets", b"".join(parts),
                  {"Content-Type": f"multipart/form-data; boundary={boundary}"})
    if code in (200, 201):
        return j.get("status", "created"), j.get("id")
    raise RuntimeError(f"{code}: {j.get('message', j)}")


def tag_assets(value, ids):
    """Upsert a hierarchical tag (PUT /api/tags) and apply it (PUT /api/tags/assets). Returns count."""
    code, j = api("PUT", "/api/tags", json.dumps({"tags": [value]}).encode(), {"Content-Type": "application/json"})
    if code != 200 or not isinstance(j, list) or not j:
        raise RuntimeError(f"tag upsert {code}: {j}")
    tag_id, n = j[0]["id"], 0
    for i in range(0, len(ids), 500):
        code, r = api("PUT", "/api/tags/assets", json.dumps({"tagIds": [tag_id], "assetIds": ids[i:i + 500]}).encode(),
                      {"Content-Type": "application/json"})
        if code != 200:
            raise RuntimeError(f"tag apply {code}: {r}")
        n += r.get("count", 0) if isinstance(r, dict) else sum(1 for x in r if x.get("success"))
    return n


# ---------- scanning ----------

def sha1(p):
    h = hashlib.sha1()
    try:
        with open(p, "rb") as f:
            for blk in iter(lambda: f.read(1 << 20), b""):
                h.update(blk)
        return h.hexdigest()
    except OSError:
        return None


# App / non-camera sources, matched on folder + file name (and EXIF Software). First hit wins.
SOURCES = [
    ("Screenshot", re.compile(r"screenshot|screen ?shot|screen_?recording|scrnli", re.I), None),
    ("WhatsApp", re.compile(r"whatsapp|(^|/)(img|vid)-\d{8}-wa\d+", re.I), None),
    ("Facebook", re.compile(r"facebook|(^|/)fb_img_|messenger|(^|/)received_\d+", re.I), None),
    ("Instagram", re.compile(r"instagram", re.I), re.compile(r"instagram", re.I)),
    ("Snapchat", re.compile(r"snapchat", re.I), None),
    ("Twitter / X", re.compile(r"twitter|(^|/)twimg", re.I), None),
    ("Telegram", re.compile(r"telegram", re.I), None),
    ("Bixby Vision", re.compile(r"bixby", re.I), None),
    ("Download", re.compile(r"(^|/)downloads?(/|$)", re.I), None),
]


def source_of(rel, camera, software):
    for name, path_re, sw_re in SOURCES:
        if path_re.search(rel) or (sw_re and software and sw_re.search(software)):
            return name
    return camera or ""


# Friendly names for phone model codes (extend as needed)
MODEL_NAMES = {
    "SM-G930F": "Galaxy S7", "SM-G935F": "Galaxy S7 edge", "SM-G950F": "Galaxy S8", "SM-G955F": "Galaxy S8+",
    "SM-G960F": "Galaxy S9", "SM-G965F": "Galaxy S9+", "SM-G970F": "Galaxy S10e", "SM-G973F": "Galaxy S10",
    "SM-G975F": "Galaxy S10+", "SM-N950F": "Galaxy Note8", "SM-N960F": "Galaxy Note9",
    "SM-G991B": "Galaxy S21", "SM-G996B": "Galaxy S21+", "SM-G998B": "Galaxy S21 Ultra",
    "SM-S901B": "Galaxy S22", "SM-S906B": "Galaxy S22+", "SM-S908B": "Galaxy S22 Ultra",
    "SM-S911B": "Galaxy S23", "SM-S916B": "Galaxy S23+", "SM-S918B": "Galaxy S23 Ultra",
    "SM-S921B": "Galaxy S24", "SM-S926B": "Galaxy S24+", "SM-S928B": "Galaxy S24 Ultra",
}


def _camera_name(make, model):
    make, model = (make or "").strip(), (model or "").strip()
    if not model:
        return make
    nice = MODEL_NAMES.get(model.upper())
    if nice:
        return f"{nice} ({model})"
    if make and model.lower().startswith(make.split()[0].lower()):
        make = ""
    return " ".join(x for x in (make, model) if x)


def _first(row, *keys):
    """First non-empty value among exiftool CSV columns whose name ends with any of keys."""
    for k in keys:  # exact column first (EXIF Make/Model), then vendor variants (AndroidModel etc.)
        v = (row.get(k) or "").strip()
        if v and v != "-":
            return v
    for k in keys:
        for col, v in row.items():
            c = (col or "").lower()
            if c.endswith(k.lower()) and not c.startswith("lens") and v and v.strip() and v.strip() != "-":
                return v.strip()
    return ""


META_TAGS = ["-DateTimeOriginal", "-CreateDate", "-LensModel", "-ISO", "-FNumber", "-ExposureTime", "-FocalLength",
             "-Composite:GPSLatitude", "-Composite:GPSLongitude", "-ImageWidth", "-ImageHeight", "-RawFileName",
             "-PreservedFileName"]


def _meta(row):
    dt = _first(row, "DateTimeOriginal") or _first(row, "CreateDate")
    m = {"dt": dt[:19] if re.match(r"\d{4}:\d\d:\d\d \d\d:\d\d:\d\d", dt or "") and not dt.startswith("0000") else "",
         "model": (row.get("Model") or "").strip(), "lens": (row.get("LensModel") or "").strip(),
         "raw": (row.get("RawFileName") or row.get("PreservedFileName") or "").strip()}
    for k, col in (("iso", "ISO"), ("f", "FNumber"), ("exp", "ExposureTime"), ("fl", "FocalLength"),
                   ("lat", "GPSLatitude"), ("lon", "GPSLongitude"), ("w", "ImageWidth"), ("h", "ImageHeight")):
        m[k] = _num((row.get(col) or "").strip())
    return m


def cameras(paths):
    """exiftool -> {path: ("camera name", "Software", meta)}; empty name = no camera info. meta = capture time,
    model, lens, exposure, GPS, dimensions (numeric, -n) for the upgrade checks and date grouping.
    Photos: EXIF Make/Model. Videos: any *Make*/*Model* tag (phones write them as QuickTime Keys /
    Android / vendor tags, often at the end of the file, so videos are read without -fast2)."""
    out = {}
    vids = [p for p in paths if Path(p).suffix.lower() in VIDEO]
    imgs = [p for p in paths if Path(p).suffix.lower() not in VIDEO]
    done = 0
    for group, args in ((imgs, ["-fast2", "-Make", "-Model", "-Software", *META_TAGS]),
                        (vids, ["*Make*", "*Model*", "-Software", "-Encoder", "-CreateDate", "-ImageWidth", "-ImageHeight"])):
        args = [a if a.startswith("-") else "-" + a for a in args]
        for i in range(0, len(group), 200):
            check_stop()
            chunk = group[i:i + 200]
            r = subprocess.run(["exiftool", "-q", "-m", "-n", "-csv", *args, "-charset", "filename=utf8", "-@", "-"],
                               input="\n".join(chunk) + "\n", capture_output=True, text=True)
            for row in csv.DictReader(r.stdout.splitlines()):
                make = _first(row, "Make", "Manufacturer")
                model = _first(row, "Model")
                out[row["SourceFile"]] = (_camera_name(make, model), _first(row, "Software", "Encoder"), _meta(row))
            done += len(chunk)
            set_progress(done=done)
    return out


# ---------- upgrade checks ----------
# Frame-specific checks pin down one shot; supporting ones only narrow it down. Verified = at least two
# checks agree, at least one frame-specific, nothing disagrees. Any disagreement = differs. Aspect ratio
# can disagree (different crop) but never counts as agreement.
FRAME = {"time", "exposure", "gps", "picture"}
PIC_OK, PIC_BAD = 10, 22  # dHash Hamming distance (of 64): same picture <= 10, different >= 22


def _dt(v):
    for f in ("%Y:%m:%d %H:%M:%S", "%Y-%m-%d %H:%M:%S"):
        try:
            return datetime.datetime.strptime((v or "")[:19], f)
        except ValueError:
            pass
    return None


def _norm(v):
    return re.sub(r"\s+", " ", (v or "").strip().lower())


def _metres(a, b, c, d):
    p = math.pi / 180
    h = math.sin((c - a) * p / 2) ** 2 + math.cos(a * p) * math.cos(c * p) * math.sin((d - b) * p / 2) ** 2
    return 12742000 * math.asin(math.sqrt(min(1, h)))


def evaluate(m, t, pic=None):
    """Compare local metadata m with immich twin t. Returns ({check: [state, note]}, verdict).
    state: ok / bad / ? ; verdict: verified / differs / unsure."""
    c = {}
    a, b = _dt(m.get("dt")), _dt(t.get("dt"))
    if a and b:
        d = abs((a - b).total_seconds())
        if d <= 2:
            c["time"] = ["ok", "Same second"]
        elif d <= 86400:
            c["time"] = ["ok", "Within a day"]
        elif not t.get("model"):  # no camera data on immich's copy (e.g. via Facebook): its date is often the upload date
            c["time"] = ["?", f"{d / 86400:.0f} days apart - immich's copy has no camera data, so its date may be an upload date"]
        else:
            c["time"] = ["bad", f"{d / 86400:.0f} days apart"]
    else:
        c["time"] = ["?", "Missing on " + ("both" if not a and not b else "this file" if not a else "immich")]
    if m.get("model") and t.get("model"):
        c["camera"] = ["ok", m["model"]] if _norm(m["model"]) == _norm(t["model"]) else ["bad", f"{m['model']} vs {t['model']}"]
    else:
        c["camera"] = ["?", "Missing"]
    if m.get("lens") and t.get("lens"):  # lens names vary between tools - never a disagreement
        c["lens"] = ["ok", m["lens"]] if _norm(m["lens"]) == _norm(t["lens"]) else ["?", f"{m['lens']} vs {t['lens']}"]
    else:
        c["lens"] = ["?", "Missing"]
    pairs = [(k, m.get(k), t.get(k)) for k in ("iso", "f", "exp", "fl") if m.get(k) is not None and t.get(k) is not None]
    tol = {"iso": lambda x, y: abs(x - y) < 1, "f": lambda x, y: abs(x - y) < 0.06,
           "exp": lambda x, y: abs(x - y) <= 0.02 * max(x, y), "fl": lambda x, y: abs(x - y) < 0.6}
    if len(pairs) >= 3:
        diff = [k for k, x, y in pairs if not tol[k](x, y)]
        c["exposure"] = ["ok", "Shutter / aperture / ISO / focal length match"] if not diff else ["bad", "Differs: " + ", ".join(diff)]
    else:
        c["exposure"] = ["?", "Missing"]
    if None not in (m.get("lat"), m.get("lon"), t.get("lat"), t.get("lon")):
        d = _metres(m["lat"], m["lon"], t["lat"], t["lon"])
        c["gps"] = ["ok", f"{d:.0f} m"] if d <= 50 else ["bad", f"{d / 1000:.1f} km apart"] if d > 1000 else ["?", f"{d:.0f} m"]
    else:
        c["gps"] = ["?", "Missing"]
    if m.get("w") and m.get("h") and t.get("w") and t.get("h"):
        r1 = max(m["w"], m["h"]) / min(m["w"], m["h"])
        r2 = max(t["w"], t["h"]) / min(t["w"], t["h"])
        c["aspect"] = ["ok", f"{r1:.2f}"] if abs(r1 - r2) <= 0.02 * r2 else ["bad", f"{r1:.2f} vs {r2:.2f} - cropped differently"]
    else:
        c["aspect"] = ["?", "Missing"]
    if pic is None:
        c["picture"] = ["?", "Not compared yet"]
    elif pic < 0:
        c["picture"] = ["?", "Couldn't compare"]
    else:
        c["picture"] = ["ok", "Looks the same"] if pic <= PIC_OK else ["bad", "Looks different"] if pic >= PIC_BAD else ["?", "Similar, not certain"]
    oks = [k for k, v in c.items() if v[0] == "ok" and k != "aspect"]  # aspect only ever disagrees - the picture check already implies it
    if any(v[0] == "bad" for v in c.values()):
        verdict = "differs"
    elif len(oks) >= 2 and FRAME & set(oks):
        verdict = "verified"
    else:
        verdict = "unsure"
    return c, verdict


def dhash(data):
    """64-bit difference hash of an image (bytes) - survives resizing and recompression."""
    im = Image.open(io.BytesIO(data))
    im.draft("L", (64, 64))
    im = ImageOps.exif_transpose(im).convert("L").resize((9, 8), Image.LANCZOS)
    px = list(im.tobytes())  # 8-bit grey: one byte per pixel (getdata is deprecated in Pillow 13)
    return sum(1 << i for i in range(64) if px[(i // 8) * 9 + i % 8] > px[(i // 8) * 9 + i % 8 + 1])


def twin_thumb(asset_id, fetch=True, size="thumbnail"):
    """immich's own thumbnail (or, for the A/B view, its larger preview) for an asset, cached in CACHE/immich.
    Only fetched when asked (Compare / Upgrade)."""
    if not re.fullmatch(r"[0-9a-f-]{36}", asset_id or ""):
        return None
    cf = CACHE / "immich" / (asset_id + (".img" if size == "thumbnail" else ".preview.img"))
    if cf.exists():
        return cf.read_bytes()
    if not fetch:
        return None
    key = KEYS.get(ACTIVE, "")
    req = urllib.request.Request(f"{IMMICH_URL}/api/assets/{asset_id}/thumbnail?size={size}", headers={"x-api-key": key})
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            data = resp.read()
    except urllib.error.HTTPError as e:
        raise RuntimeError(f"immich thumbnail {e.code}" + (" - add asset.view to this API key" if e.code in (401, 403) else ""))
    cf.parent.mkdir(parents=True, exist_ok=True)
    cf.write_bytes(data)
    return data


def compare_picture(p, asset_id, fetch=True):
    """Hamming distance between this file's and immich's thumbnail fingerprints; -1 = couldn't compare, None = not fetched."""
    theirs = twin_thumb(asset_id, fetch)
    if theirs is None:
        return None
    try:
        mine, ct = thumb_bytes(p)
        if ct != "image/jpeg":
            return -1
        return bin(dhash(mine) ^ dhash(theirs)).count("1")
    except Exception as e:
        print(f"picture compare failed: {p}: {e}", flush=True)
        return -1


MAX_TWINS = 60  # same-named immich assets compared per file

def check_item(it, pics=None):
    """(Re)evaluate one filename-match item in place. pics: {asset id: picture distance} from a Compare.
    Several same-named assets: the best-looking one goes first and the checks run against it."""
    if it.get("status") != "name" or not it.get("twins"):
        it.pop("checks", None)
        it["verdict"] = ""
        return
    if pics is not None:
        it["pics"] = dict(it.get("pics") or {}, **pics)
    pics = it.get("pics") or {}
    m = it.get("meta") or {}

    def rank(t):
        """Most likely copy first: run every check against it - capture time, camera, lens, exposure, GPS,
        aspect, picture. Any disagreement sinks it; then the most agreements; then the closest picture."""
        d = pics.get(t["id"])
        c, _ = evaluate(m, t, d)
        bad = sum(v[0] == "bad" for v in c.values())
        ok = sum(v[0] == "ok" for v in c.values())
        return (bad > 0, -ok, d is None or d < 0, d if d is not None and d >= 0 else 99)
    it["twins"].sort(key=rank)
    it["pic"] = pics.get(it["twins"][0]["id"])
    if len(it["twins"]) > 1 and it["pic"] is None:
        it.pop("checks", None)
        it["verdict"] = "multi"
        return
    it["checks"], it["verdict"] = evaluate(it.get("meta") or {}, it["twins"][0], it.get("pic"))


def compare_all(it, mine=None, fetch=True):
    """Picture distance from this file (mine: thumbnail bytes, else made from its path) to every same-named asset."""
    try:
        if mine is None:
            mine, ct = thumb_bytes(it["path"])
            if ct != "image/jpeg":
                mine = None
        h = dhash(mine) if mine else None
    except Exception as e:
        print(f"picture compare failed: {it['path']}: {e}", flush=True)
        h = None
    out = {}
    for t in it["twins"][:MAX_TWINS]:
        theirs = twin_thumb(t["id"], fetch)
        if theirs is None:
            continue
        try:
            out[t["id"]] = bin(h ^ dhash(theirs)).count("1") if h is not None else -1
        except Exception:
            out[t["id"]] = -1
    return out


def fetch_pictures(paths):
    """Job: fetch immich thumbnails for these filename matches (cached) and run the picture check."""
    res = {"done": 0, "skipped": [], "failed": []}
    with state_lock:
        by = {it["path"]: it for it in state["items"]}
    for p in job_iter(paths, res, "compare"):
        it = by.get(p)
        if not it or it.get("status") != "name" or not it.get("twins"):
            res["skipped"].append([p, "not a filename match"])
            continue
        try:
            d = compare_all(it)
            with state_lock:
                check_item(it, d)
            res["done"] += 1
            res.setdefault("verdicts", {}).setdefault(it["verdict"], 0)
            res["verdicts"][it["verdict"]] += 1
        except Exception as e:
            res["failed"].append([p, str(e)])
            if "asset.view" in str(e):
                res["error"] = str(e)
                break
    return res


def decodes(p):
    """True if the image decodes fully. Damaged files must never replace a good immich copy."""
    if Path(p).suffix.lower() not in IMAGE:
        return True
    try:
        with Image.open(p) as im:
            im.draft("RGB", (512, 512))  # JPEG: still walks the whole entropy stream, at a fraction of the cost
            im.load()
        return True
    except Exception:
        return False


def walk(root, excludes):
    """excludes: folder names (skipped at any depth) or paths relative to root (contain '/' or match a top-level dir)."""
    names = {e for e in excludes if "/" not in e}
    rels = {e.strip("/") for e in excludes}
    skip = SKIP_DIRS | names
    for dp, dns, fns in os.walk(root):
        reld = os.path.relpath(dp, root)
        dns[:] = sorted(d for d in dns if d not in skip and not d.startswith(".Trash")
                        and (d if reld == "." else f"{reld}/{d}") not in rels)
        for n in sorted(fns):
            if n.startswith("._"):
                continue
            if Path(n).suffix.lower() in MEDIA:
                yield os.path.join(dp, n)


class Stopped(Exception):
    pass


def check_stop():
    if state.get("cancel"):
        raise Stopped()


def match_status(h, name, size, have, loose, names):
    """(status, loose, twins) for one file's SHA-1 against an account's index.
    h == "" is a quick check: filename + file size only, nothing read. A name + size match counts as in immich,
    flagged loose (not byte-proven, so never recycled); same name with another size is a filename match."""
    if h is None:
        return "unreadable", False, []
    if h == "":
        twins = names.get(name.lower(), [])
        if (name.lower(), size) in loose or any(t.get("size") == size for t in twins):
            return "sha1", True, []
        return ("name" if twins else "missing"), False, twins
    if h in have:
        return "sha1", False, []
    if (name.lower(), size) in loose:
        return "sha1", True, []
    twins = names.get(name.lower(), [])
    return ("name" if twins else "missing"), False, twins


def quick_item(p, root, h, have, loose, names):
    """A provisional result while the scan runs - no camera, source or decode check yet."""
    try:
        st = os.stat(p)
        size, mtime = st.st_size, st.st_mtime
    except OSError:
        size, mtime = 0, 0
    name = os.path.basename(p)
    rel = os.path.relpath(p, root)
    status, by_size, twins = match_status(h, name, size, have, loose, names)
    return {"path": p, "rel": rel, "name": name, "size": size, "mtime": mtime, "status": status, "twins": twins,
            "kind": "video" if Path(p).suffix.lower() in VIDEO else "image", "camera": "",
            "source": source_of(rel, "", ""), "meta": {}, "day": "", "damaged": False, "loose": by_size,
            "protected": any(under(p, l) for l in LIBRARY_PATHS), "partial": True}


def scan(root, excludes, quick=False):
    try:
        set_progress(running=True, complete=False, quick=quick, phase="Reading Immich checksums", done=0, total=0, root=root,
                     error="", items=[], partial=[], cur="", bytes=0, started=time.time(), finished=0, cancel=False)
        with state_lock:
            known.clear()
        owner, email = account()
        have, loose = immich_index(owner)
        set_progress(weak=bool(quick or loose))
        try:
            names = immich_names(owner)
        except Exception as e:  # never let the same-name check break a scan
            print(f"same-name lookup failed: {e}", flush=True)
            names = {}
        set_progress(account=email)
        set_progress(phase="Listing files")
        files = []
        for f in walk(root, excludes):
            files.append(f)
            if len(files) % 500 == 0:
                check_stop()
                set_progress(phase=f"Listing files ({len(files):,})", cur=os.path.dirname(f))
        set_progress(phase=("Quick check (filename + size)" if quick else "Hashing files (SHA-1)"),
                     total=len(files), done=0)
        hashes = {}
        hash_fn = (lambda f: "") if quick else (lambda f: None if state.get("cancel") else sha1(f))
        with ThreadPoolExecutor(max_workers=1 if quick else 4) as ex:
            for i, (p, h) in enumerate(zip(files, ex.map(hash_fn, files)), 1):
                hashes[p] = h
                it = quick_item(p, root, h, have, loose, names)
                with state_lock:
                    state["partial"].append(it)
                    state["bytes"] += it["size"]
                    if h is not None:
                        known[p] = h  # thumbnails of results so far; actions stay refused until the scan is done
                if i % 25 == 0 or i == len(files):
                    set_progress(done=i, cur=p)
                    check_stop()
        set_progress(phase="Reading camera EXIF", total=len(files), done=0, cur="")
        cams = cameras(files)
        todo = [] if quick else [p for p in files if hashes[p] and hashes[p] not in have]  # only files we might upload / upgrade
        set_progress(phase="Checking files decode", total=len(todo), done=0)
        broken = set()
        with ThreadPoolExecutor(max_workers=4) as ex:
            for i, (p, ok) in enumerate(zip(todo, ex.map(lambda f: True if state.get("cancel") else decodes(f), todo)), 1):
                if not ok:
                    broken.add(p)
                if i % 10 == 0 or i == len(todo):
                    set_progress(done=i, cur=p)
                    check_stop()
        lib = any(under(root, l) or under(l, root) for l in LIBRARY_PATHS)
        items = []
        for p in files:
            h = hashes[p]
            try:
                st = os.stat(p)
                size, mtime = st.st_size, st.st_mtime
            except OSError:
                size, mtime = 0, 0
            status, by_size, twins = match_status(h, os.path.basename(p), size, have, loose, names)
            items.append({"path": p, "rel": os.path.relpath(p, root), "name": os.path.basename(p),
                          "size": size, "mtime": mtime, "status": status,
                          "twins": twins,
                          "kind": "video" if Path(p).suffix.lower() in VIDEO else "image",
                          "camera": cams.get(p, ("", "", {}))[0],
                          "source": source_of(os.path.relpath(p, root), *cams.get(p, ("", "", {}))[:2]),
                          "meta": cams.get(p, ("", "", {}))[2],
                          "day": (cams.get(p, ("", "", {}))[2].get("dt") or "")[:10].replace(":", "-"),
                          "damaged": p in broken, "loose": by_size,
                          "protected": any(under(p, l) for l in LIBRARY_PATHS)})
        for it in items:
            if it["status"] == "name":
                # picture checks from an earlier fetch are reused from the cache
                check_item(it, compare_all(it, fetch=False) or None)
        with state_lock:
            known.clear()
            known.update({p: h for p, h in hashes.items() if h is not None})
        set_progress(phase="Done" + (" - inside an immich library folder, delete disabled" if lib else ""),
                     items=items, partial=[], cur="", finished=time.time(), quick=quick)
    except Stopped:
        set_progress(phase="Stopped", error="Scan stopped", items=[], partial=[], cur="")
    except Exception as e:
        traceback.print_exc()
        set_progress(phase="Failed", error=str(e), partial=[], cur="")
    finally:
        set_progress(running=False)


# ---------- local folders (on the browser's computer) ----------
# The browser hashes the files itself and sends only names, sizes and SHA-1s; a file's bytes only come
# here when it's uploaded, and are checked against the scan's hash before they go on to immich.
# Local items are never in `known`, so copy / move / recycle / delete refuse them by construction.

LOCAL = "This computer: "


def _folder(f):
    return (f or "Local folder").replace("/", "-").strip() or "Local folder"


def local_index():
    owner, email = account()
    have, loose = immich_index(owner)
    try:
        names = immich_names(owner)
    except Exception as e:
        print(f"same-name lookup failed: {e}", flush=True)
        names = {}
    return have, loose, names, email


def local_item(folder, f, have, loose, names):
    rel = str(f.get("rel", "")).strip("/")
    name = os.path.basename(rel)
    if not rel or Path(name).suffix.lower() not in MEDIA:
        return None
    h = str(f.get("sha1") or "").lower()
    size, mtime = int(f.get("size") or 0), float(f.get("mtime") or 0)
    status, by_size, twins = match_status(h, name, size, have, loose, names)
    return {"path": f"{LOCAL}{folder}/{rel}", "rel": rel, "name": name, "size": size, "mtime": mtime,
            "status": status, "twins": twins, "kind": "video" if Path(name).suffix.lower() in VIDEO else "image",
            "camera": "", "source": source_of(rel, "", ""), "meta": {}, "day": "", "damaged": False,
            "loose": by_size, "protected": True, "local": True, "sha1": h}


LOCAL_RUN = {}  # the local scan in progress: token, folder, index
LOCAL_STALE = 90  # seconds without a batch before a local scan counts as abandoned (tab closed)


def local_start(folder, total, quick=False):
    folder = _folder(folder)
    have, loose, names, email = local_index()
    token = uuid.uuid4().hex
    with state_lock:
        if state["running"] or job["running"]:
            return {"error": "Wait for the scan / job to finish"}
        LOCAL_RUN.clear()
        LOCAL_RUN.update(token=token, folder=folder, idx=(have, loose, names))
        known.clear()
        state.update(complete=False, weak=bool(quick or loose), running=True, cancel=False, phase=("Quick check (filename + size)" if quick else "Hashing files (SHA-1)"), done=0, total=int(total or 0),
                     root=f"{LOCAL}{folder}", error="", items=[], partial=[], cur="", account=email,
                     owner=token, beat=time.time(), started=time.time(), finished=0, quick=bool(quick))
    return {"token": token, "root": f"{LOCAL}{folder}", "weak": bool(quick or loose)}


def local_batch(token, files, done, cur, nbytes=0):
    with state_lock:
        if not token or state.get("owner") != token:
            return {"error": "This scan was stopped or taken over"}
        have, loose, names = LOCAL_RUN["idx"]
        folder = LOCAL_RUN["folder"]
    new = [it for it in (local_item(folder, f, have, loose, names) for f in files) if it]
    with state_lock:
        state["partial"].extend(new)
        state.update(done=int(done or 0), cur=str(cur or "")[:400], beat=time.time(), bytes=int(nbytes or 0))
        stop = bool(state.get("cancel"))
    return {"items": new, "cancel": stop}


def local_end(token, cancel, keep=False):
    """keep: the page that ran the scan was reloaded - keep what was matched so far as the results."""
    with state_lock:
        if not token or state.get("owner") != token:
            return {"error": "This scan was stopped or taken over"}
        items = state["partial"]
        if keep:
            n, total = len(items), state.get("total", 0)
        if (cancel or state.get("cancel")) and not keep:
            state.update(running=False, owner="", phase="Stopped", error="Scan stopped", items=[], partial=[], cur="")
            LOCAL_RUN.clear()
            return {"ok": True, "stopped": True}
    for it in items:
        check_item(it)
    with state_lock:
        state.update(running=False, owner="", phase="Done", items=items, partial=[], cur="", complete=not keep,
                     done=len(items), total=len(items), finished=time.time())
        LOCAL_RUN.clear()
    if keep:
        return {"ok": True, "kept": n, "total": total}
    return {"ok": True}


def local_stale():
    """A local scan whose browser went away (tab closed, laptop asleep) must not block PhotoCopy for good."""
    with state_lock:
        if state.get("owner") and time.time() - state.get("beat", 0) > LOCAL_STALE:
            state.update(running=False, owner="", phase="Stopped", error="Local scan abandoned - the browser stopped reporting",
                         items=[], partial=[], cur="")
            LOCAL_RUN.clear()


def local_scan(folder, files):
    """Whole list at once (account switch: re-match hashes the browser already has)."""
    folder = _folder(folder)
    have, loose, names, email = local_index()
    quick = any(not f.get("sha1") for f in files)
    items = []
    for f in files:
        it = local_item(folder, f, have, loose, names)
        if it:
            items.append(it)
    for it in items:
        check_item(it)
    with state_lock:
        known.clear()
    set_progress(running=False, phase="Done", error="", root=f"{LOCAL}{folder}", items=items, account=email, complete=True,
                 quick=quick, weak=bool(quick or loose),
                 done=len(items), total=len(items), started=time.time(), finished=time.time())
    return items


def local_compare(p, data, w, h):
    """A filename match from this computer: the browser sends its own thumbnail (and the picture's size),
    PhotoCopy compares it with immich's thumbnail. Returns the item's new checks."""
    with state_lock:
        it = next((i for i in state["items"] if i["path"] == p and i.get("local")), None)
    if not it or it.get("status") != "name" or not it.get("twins"):
        return {"error": "not a filename match"}
    d = compare_all(it, data)
    with state_lock:
        if w > 0 and h > 0:
            it["meta"] = dict(it.get("meta") or {}, w=w, h=h)
        check_item(it, d)
        return {k: it.get(k) for k in ("pic", "pics", "twins", "checks", "verdict", "meta")}


def compare_one(p):
    """The viewer's Compare for a file on the NAS - answered straight away, not as a job."""
    with state_lock:
        it = next((i for i in state["items"] if i["path"] == p and not i.get("local")), None)
    if not it or it.get("status") != "name" or not it.get("twins"):
        return {"error": "not a filename match"}
    d = compare_all(it)
    with state_lock:
        check_item(it, d)
        return {k: it.get(k) for k in ("pic", "pics", "twins", "checks", "verdict", "meta")}


def local_upload(p, stream, length):
    """One local file's bytes -> temp file (hash checked against the scan) -> immich. Returns a dict."""
    with state_lock:
        it = next((i for i in state["items"] if i["path"] == p and i.get("local")), None)
    if not it:
        return {"error": "not in current scan"}
    if it["status"] != "missing":
        return {"skipped": "already in immich" if it["status"] == "sha1" else "filename match - upgrade isn't available for local folders"}
    tmp = CACHE / "local" / uuid.uuid4().hex
    tmp.mkdir(parents=True, exist_ok=True)
    f = tmp / it["name"].replace("/", "_")
    try:
        h, left = hashlib.sha1(), length
        with open(f, "wb") as out:
            while left > 0:
                blk = stream.read(min(1 << 20, left))
                if not blk:
                    break
                h.update(blk)
                out.write(blk)
                left -= len(blk)
        if left or (it["sha1"] and h.hexdigest() != it["sha1"]):
            return {"error": "file changed since the scan - scan again"}
        os.utime(f, (it["mtime"], it["mtime"]))
        if not decodes(str(f)):
            with state_lock:
                it["damaged"] = True
            return {"skipped": "damaged - doesn't decode"}
        s, aid = upload(str(f))
        set_status({p}, "sha1")
        return {"status": s, "id": aid}
    except Exception as e:
        traceback.print_exc()
        return {"error": str(e)}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def local_finish(created, done, descriptor, albums):
    """After a local upload run: tag the new assets, file them into albums named after their folders."""
    res = {}
    if created:
        d = (descriptor or "").replace("/", "-").strip()
        res["tag"] = "src_photocopy/" + time.strftime("%Y-%m-%d") + (f" - {d}" if d else "")
        try:
            res["tagged"] = tag_assets(res["tag"], created)
        except Exception as e:
            res["failed"] = [["(tagging)", str(e)]]
    if albums and done:
        with state_lock:
            root = state["root"]
            rels = {i["path"]: i["rel"] for i in state["items"] if i.get("local")}
        top = root[len(LOCAL):] if root.startswith(LOCAL) else "Local folder"
        groups = {}
        for p, aid in done:
            if p in rels and aid:
                rel = os.path.dirname(rels[p])
                groups.setdefault(top + (f" / {rel.replace('/', ' / ')}" if rel else ""), []).append(aid)
        if groups:
            try:
                made, added = album_assets(groups)
                res["albums"] = f"{added} added to {len(groups)} album(s), {made} new"
            except Exception as e:
                res.setdefault("failed", []).append(["(albums)", str(e)])
    return res


# ---------- background jobs (copy / upload / upgrade / recycle / delete) ----------

job = {"kind": "", "total": 0, "done": 0, "running": False, "cancel": False, "log": [], "result": None}
LIVE = {"upload": ("status", "sha1"), "upgrade": ("status", "sha1"), "recycle": ("remove", None), "delete": ("remove", None)}


def job_iter(paths, res, kind):
    """Yield paths one by one; after each, log its outcome (from res) and apply it to the live item list.
    Stops early when the job is cancelled."""
    prev = None
    snap = (0, 0, 0)

    def settle(p):
        d, s, f = res["done"], len(res["skipped"]), len(res["failed"])
        if f > snap[2]:
            out = "failed: " + res["failed"][-1][1]
        elif s > snap[1]:
            out = "skipped: " + res["skipped"][-1][1]
        elif d > snap[0]:
            out = "done"
            how, st = LIVE.get(kind, (None, None))
            if how == "status":
                set_status({p}, st)
            elif how == "remove":
                remove_items({p})
        else:
            out = "done"
        with state_lock:
            job["log"].append([p, out])
            job["done"] += 1
        return d, s, f

    for p in paths:
        if prev is not None:
            snap = settle(prev)
        if job["cancel"]:
            prev = None
            res.setdefault("stopped", True)
            break
        prev = p
        yield p
    if prev is not None:
        settle(prev)


def run_job(kind, fn, *args):
    try:
        res = fn(*args)
    except Exception as e:
        traceback.print_exc()
        res = {"error": str(e)}
    with state_lock:
        job["result"] = res
        job["running"] = False


def set_status(paths, status):
    with state_lock:
        for it in state["items"]:
            if it["path"] in paths:
                it["status"] = status


def remove_items(paths):
    with state_lock:
        state["items"] = [it for it in state["items"] if it["path"] not in paths]
        for p in paths:
            known.pop(p, None)


# ---------- thumbnails ----------

VIEW_MAX = 8192  # browsers choke on very wide panoramas - /file serves a downscaled copy past this


def view_bytes(p):
    """Original bytes if a browser can show it, else a VIEW_MAX JPEG rendition (cached)."""
    try:
        with Image.open(p) as im:
            w, h = im.size
    except Exception:
        return None
    if max(w, h) <= VIEW_MAX:
        return None
    st = os.stat(p)
    key = hashlib.sha1(f"view|{p}|{st.st_mtime_ns}|{st.st_size}".encode()).hexdigest()
    cf = CACHE / key[:2] / (key + ".jpg")
    if cf.exists():
        return cf.read_bytes()
    im = Image.open(p)
    im.draft("RGB", (VIEW_MAX, VIEW_MAX))
    im = ImageOps.exif_transpose(im)
    im.thumbnail((VIEW_MAX, VIEW_MAX))
    if im.mode not in ("RGB", "L"):
        im = im.convert("RGB")
    buf = io.BytesIO()
    im.save(buf, "JPEG", quality=88)
    data = buf.getvalue()
    try:
        cf.parent.mkdir(parents=True, exist_ok=True)
        cf.write_bytes(data)
    except OSError:
        pass
    return data


PLACEHOLDER = ('<svg xmlns="http://www.w3.org/2000/svg" width="320" height="240" viewBox="0 0 320 240">'
               '<rect width="320" height="240" fill="#333"/><text x="160" y="128" font-family="sans-serif" '
               'font-size="22" fill="#aaa" text-anchor="middle">{}</text></svg>')


PREVIEW_MAX = 1 << 30  # transcode at most 1 GB per preview

def video_still(p):
    """One frame of a video as JPEG bytes, or None."""
    for ss in ("1", "0"):
        r = subprocess.run(["ffmpeg", "-v", "error", "-ss", ss, "-i", p, "-frames:v", "1",
                            "-vf", f"scale={THUMB * 2}:-2", "-f", "image2pipe", "-vcodec", "mjpeg", "-"],
                           capture_output=True, timeout=60)
        if r.returncode == 0 and len(r.stdout) > 500:
            return r.stdout
    return None

def video_preview(p, out):
    """Transcode a video the browser can't play (3GP, AVI, MTS...) to a small H.264 MP4. True if it worked."""
    tmp = str(out) + ".part"
    r = subprocess.run(["ffmpeg", "-v", "error", "-y", "-i", p, "-map", "0:v:0", "-map", "0:a:0?",
                        "-vf", "scale='min(1280,iw)':-2", "-c:v", "libx264", "-preset", "veryfast", "-crf", "24",
                        "-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "128k", "-movflags", "+faststart", "-f", "mp4", tmp],
                       capture_output=True, timeout=1800)
    if r.returncode == 0 and os.path.getsize(tmp) > 1000:
        os.replace(tmp, out)
        return True
    print(f"preview failed: {p}: {r.stderr.decode(errors='replace')[-300:]}", flush=True)
    try:
        os.remove(tmp)
    except OSError:
        pass
    return False

def nas_preview(p):
    """Cached browser-playable copy of a video on the NAS - path of the MP4, or None."""
    st = os.stat(p)
    if st.st_size > PREVIEW_MAX:
        return None
    key = hashlib.sha1(f"{p}|{st.st_mtime_ns}|{st.st_size}".encode()).hexdigest()
    out = CACHE / "preview" / (key + ".mp4")
    if out.exists():
        return out
    out.parent.mkdir(parents=True, exist_ok=True)
    return out if video_preview(p, out) else None

def local_media(stream, length, ext, what):
    """A file sent from this computer -> still (JPEG bytes) or preview (MP4 bytes); nothing is kept."""
    if ext not in VIDEO or length <= 0 or length > PREVIEW_MAX:
        stream.read(length)
        return None
    d = CACHE / "local" / "media"
    d.mkdir(parents=True, exist_ok=True)
    src = d / (uuid.uuid4().hex + ext)
    out = src.with_suffix(".mp4.out")
    try:
        with open(src, "wb") as f:
            left = length
            while left:
                b = stream.read(min(left, 1 << 20))
                if not b:
                    return None
                f.write(b); left -= len(b)
        if what == "still":
            return video_still(str(src))
        return out.read_bytes() if video_preview(str(src), out) else None
    finally:
        for x in (src, out):
            try:
                os.remove(x)
            except OSError:
                pass

def thumb_bytes(p):
    st = os.stat(p)
    key = hashlib.sha1(f"{p}|{st.st_mtime_ns}|{st.st_size}".encode()).hexdigest()
    cf = CACHE / key[:2] / (key + ".jpg")
    if cf.exists():
        return cf.read_bytes(), "image/jpeg"
    ext = Path(p).suffix.lower()
    src = None
    if ext in VIDEO:
        b = video_still(p)
        if b:
            src = io.BytesIO(b)
    if src is None and (ext in RAW or ext in VIDEO):
        for tag in ("-PreviewImage", "-JpgFromRaw", "-ThumbnailImage"):
            r = subprocess.run(["exiftool", "-b", tag, p], capture_output=True)
            if r.returncode == 0 and len(r.stdout) > 1000:
                src = io.BytesIO(r.stdout)
                break
        if src is None:
            return PLACEHOLDER.format(ext.lstrip(".").upper()).encode(), "image/svg+xml"
    try:
        im = Image.open(src or p)
        im.draft("RGB", (THUMB * 2, THUMB * 2))  # JPEG: decode at reduced scale - fast for huge panos
        im = ImageOps.exif_transpose(im)
        im.thumbnail((THUMB, THUMB))
        if im.mode not in ("RGB", "L"):
            im = im.convert("RGB")
        buf = io.BytesIO()
        im.save(buf, "JPEG", quality=80)
        data = buf.getvalue()
    except Exception as e:
        print(f"thumb failed: {p}: {type(e).__name__}: {e}", flush=True)
        return PLACEHOLDER.format("No preview").encode(), "image/svg+xml"
    try:
        cf.parent.mkdir(parents=True, exist_ok=True)
        cf.write_bytes(data)
    except OSError:
        pass
    return data, "image/jpeg"


# ---------- actions ----------

def copy_files(paths, dest, keep_tree, root, move=False):
    """Copy (or move) selected files under dest. Move never takes files out of an immich library folder."""
    dest = os.path.realpath(dest)
    if not root_of(dest):
        return {"error": f"Destination must be under {', '.join(ROOTS)}"}
    for b in BLOCKED_DEST:
        if under(dest, b):
            return {"error": f"Destination under {b} is blocked"}
    if under(dest, root):
        return {"error": "Destination is inside the scanned folder"}
    os.makedirs(dest, exist_ok=True)
    owner = os.stat(dest)
    res = {"done": 0, "skipped": [], "failed": []}
    gone = set()
    for p in job_iter(paths, res, "move" if move else "copy"):
        if p not in known:
            res["failed"].append([p, "not in current scan"])
            continue
        if move and any(under(p, l) for l in LIBRARY_PATHS):
            res["skipped"].append([p, "inside an immich library folder"])
            continue
        rel = os.path.relpath(p, root) if keep_tree else os.path.basename(p)
        target = os.path.join(dest, rel)
        if os.path.lexists(target):
            res["skipped"].append([p, "already exists at destination"])
            continue
        try:
            os.makedirs(os.path.dirname(target), exist_ok=True)
            if move:
                try:
                    os.rename(p, target)  # same filesystem - instant, bytes untouched
                except OSError as e:
                    if e.errno != errno.EXDEV:
                        raise
                    shutil.copy2(p, target)
                    if os.path.getsize(target) != os.path.getsize(p):
                        os.remove(target)
                        raise OSError("size mismatch after copy - source kept")
                    os.remove(p)
                gone.add(p)
            else:
                shutil.copy2(p, target)
            os.chown(target, owner.st_uid, owner.st_gid)
            d = os.path.dirname(target)
            while under(d, dest) and d != dest:
                os.chown(d, owner.st_uid, owner.st_gid)
                d = os.path.dirname(d)
            res["done"] += 1
        except OSError as e:
            res["failed"].append([p, str(e)])
    remove_items(gone)
    return res


def album_assets(groups):
    """{album name: [asset ids]} -> add to existing albums of that name (own account) or create them."""
    code, existing = api("GET", "/api/albums")
    if code != 200:
        raise RuntimeError(f"list albums {code}: {existing}")
    names = {x["albumName"]: x["id"] for x in existing}
    hdr = {"Content-Type": "application/json"}
    made, added = 0, 0
    for name, ids in groups.items():
        if name in names:
            for i in range(0, len(ids), 500):
                code, r = api("PUT", f"/api/albums/{names[name]}/assets", json.dumps({"ids": ids[i:i + 500]}).encode(), hdr)
                if code != 200:
                    raise RuntimeError(f"album add {code}: {r}")
                added += sum(1 for x in r if x.get("success"))
        else:
            code, r = api("POST", "/api/albums", json.dumps({"albumName": name, "assetIds": ids}).encode(), hdr)
            if code not in (200, 201):
                raise RuntimeError(f"album create {code}: {r}")
            made += 1
            added += len(ids)
    return made, added


def upload_files(paths, descriptor, albums, root, delete_after=False):
    res = {"done": 0, "skipped": [], "failed": []}
    ok, created = set(), []
    groups = {}
    for p in job_iter(paths, res, "upload"):
        if p not in known:
            res["failed"].append([p, "not in current scan"])
            continue
        if not decodes(p):
            res["skipped"].append([p, "damaged - doesn't decode"])
            continue
        try:
            s, aid = upload(p)
            if albums and aid:
                rel = os.path.dirname(os.path.relpath(p, root))
                name = os.path.basename(root.rstrip("/")) + (f" / {rel.replace('/', ' / ')}" if rel else "")
                groups.setdefault(name, []).append(aid)
            if s == "duplicate":
                res["skipped"].append([p, "already in immich - not tagged"])
            else:
                res["done"] += 1
                if aid:
                    created.append(aid)
            ok.add(p)
            if delete_after:  # bytes are in immich now (created or duplicate)
                why = move_to_recycle(p)
                if why:
                    res.setdefault("kept", []).append([p, why])
                else:
                    res["deleted"] = res.get("deleted", 0) + 1
                    remove_items({p})
        except Exception as e:
            res["failed"].append([p, str(e)])
    set_status(ok, "sha1")
    if created:
        d = (descriptor or "").replace("/", "-").strip()
        res["tag"] = "src_photocopy/" + time.strftime("%Y-%m-%d") + (f" - {d}" if d else "")
        try:
            res["tagged"] = tag_assets(res["tag"], created)
        except Exception as e:
            res["failed"].append(["(tagging)", str(e)])
    if groups:
        try:
            made, added = album_assets(groups)
            res["albums"] = f"{added} added to {len(groups)} album(s), {made} new"
        except Exception as e:
            res["failed"].append(["(albums)", str(e)])
    return res


def upgrade_files(paths, descriptor, delete_after=False, approved=(), forced=()):
    """Same-name, different-bytes: upload this file, carry the old asset's links/tags/description
    across, then trash the old asset. Logged to CACHE/upgrades.jsonl (old id -> new id).
    Guard: the picture check must pass, and the metadata checks must verify it - or the user approved
    it (can't-tell only), or forced it one by one in the compare view (also over a metadata difference).
    A failed picture check is never upgraded."""
    approved, forced = set(approved), set(forced)
    res = {"done": 0, "skipped": [], "failed": []}
    with state_lock:
        by = {it["path"]: it for it in state["items"]}
    hdr = {"Content-Type": "application/json"}
    new_ids, ok = [], set()
    for p in job_iter(paths, res, "upgrade"):
        it = by.get(p)
        if not it or p not in known:
            res["failed"].append([p, "not in current scan"])
            continue
        if it.get("damaged") or not decodes(p):
            res["skipped"].append([p, "damaged - doesn't decode, would replace a good immich copy"])
            continue
        if it["status"] != "name" or len(it.get("twins", [])) != 1:
            res["skipped"].append([p, "needs exactly one same-name asset in immich"])
            continue
        pic = (it.get("checks") or {}).get("picture", ["?"])[0]
        if it.get("pic") is None:
            res["skipped"].append([p, "picture not compared with immich's copy yet"])
            continue
        if pic == "bad":
            res["skipped"].append([p, "picture check failed - looks like a different photo"])
            continue
        if p not in forced:
            if pic != "ok":
                res["skipped"].append([p, "picture check inconclusive - approve it in the compare view to upgrade"])
                continue
            if it.get("verdict") == "differs":
                res["skipped"].append([p, "metadata differs - approve it in the compare view to upgrade"])
                continue
            if it.get("verdict") != "verified" and p not in approved:
                res["skipped"].append([p, "not verified - approve it (or its group) to upgrade"])
                continue
        old = it["twins"][0]["id"]
        try:
            code, oldj = api("GET", f"/api/assets/{old}")
            if code != 200:
                raise RuntimeError(f"read old asset {code}: {oldj.get('message', oldj)}")
            s, new = upload(p)
            if s == "duplicate" or not new:
                res["skipped"].append([p, "immich says these bytes are already there"])
                continue
            code, r = api("PUT", "/api/assets/copy", json.dumps({"sourceId": old, "targetId": new}).encode(), hdr)
            if code not in (200, 204):
                raise RuntimeError(f"copy links {code}: {r.get('message', r)}")
            tag_ids = [t["id"] for t in (oldj.get("tags") or [])]
            if tag_ids:
                code, r = api("PUT", "/api/tags/assets", json.dumps({"tagIds": tag_ids, "assetIds": [new]}).encode(), hdr)
                if code != 200:
                    raise RuntimeError(f"copy tags {code}: {r}")
            desc = ((oldj.get("exifInfo") or {}).get("description") or "").strip()
            if desc:
                code, r = api("PUT", f"/api/assets/{new}", json.dumps({"description": desc}).encode(), hdr)
                if code != 200:
                    raise RuntimeError(f"copy description {code}: {r}")
            code, r = api("DELETE", "/api/assets", json.dumps({"ids": [old], "force": False}).encode(), hdr)
            if code not in (200, 204):
                raise RuntimeError(f"trash old {code}: {r.get('message', r) if isinstance(r, dict) else r}")
            with open(CACHE / "upgrades.jsonl", "a") as f:
                f.write(json.dumps({"at": time.strftime("%Y-%m-%d %H:%M:%S"), "path": p, "old": old, "new": new,
                                    "tags": len(tag_ids), "description": bool(desc)}) + "\n")
            new_ids.append(new)
            ok.add(p)
            res["done"] += 1
            if delete_after:
                why = move_to_recycle(p)
                if why:
                    res.setdefault("kept", []).append([p, why])
                else:
                    res["deleted"] = res.get("deleted", 0) + 1
                    remove_items({p})
        except Exception as e:
            res["failed"].append([p, str(e)])
    set_status(ok, "sha1")
    if new_ids:
        d = (descriptor or "").replace("/", "-").strip()
        res["tag"] = "src_photocopy/" + time.strftime("%Y-%m-%d") + " - upgrade" + (f" - {d}" if d else "")
        try:
            res["tagged"] = tag_assets(res["tag"], new_ids)
            tag_assets("src_photocopy/upgraded", new_ids)  # one standing tag for every upgrade, all batches
            res["tag"] += '" + src_photocopy/upgraded'
        except Exception as e:
            res["failed"].append(["(tagging)", str(e)])
    return res


def move_to_recycle(p):
    """Move one source file to its share's #recycle. Returns None on success, else a reason."""
    if any(under(p, l) for l in LIBRARY_PATHS):
        return "inside an immich library folder"
    if not root_of(p) or os.path.relpath(p, root_of(p)).count("/") < 1:
        return "not inside a share"
    target = recycle_path(p)
    if os.path.lexists(target):
        base, ext = os.path.splitext(target)
        target = f"{base}.{int(time.time())}{ext}"
    try:
        os.makedirs(os.path.dirname(target), exist_ok=True)
        os.rename(p, target)
        return None
    except OSError as e:
        return str(e)


def recycle_path(p):
    """/volume1/<share>/a/b.jpg -> /volume1/<share>/#recycle/a/b.jpg (UGOS share recycle bin)."""
    root = root_of(p)
    share, rest = os.path.relpath(p, root).split("/", 1)
    return os.path.join(root, share, "#recycle", rest)


def recycle_files(paths, verify=True, kind="recycle"):
    """Move files to their share's #recycle. verify=True: only if the exact bytes are in immich.
    verify=False ("Delete"): any selected file - still never inside an immich library folder."""
    res = {"done": 0, "skipped": [], "failed": []}
    have = set()
    if verify:
        try:
            owner, _ = account()
            have = immich_checksums(owner)
        except Exception as e:
            return {"error": str(e)}
    gone = set()
    for p in job_iter(paths, res, kind):
        if p not in known:
            res["failed"].append([p, "not in current scan"])
            continue
        if any(under(p, l) for l in LIBRARY_PATHS):
            res["skipped"].append([p, "inside an immich library folder"])
            continue
        if not root_of(p) or os.path.relpath(p, root_of(p)).count("/") < 1:
            res["skipped"].append([p, "not inside a share"])
            continue
        if verify:
            h = sha1(p)
            if h is None or h != known[p] or h not in have:
                res["skipped"].append([p, "bytes not confirmed in immich"])
                continue
        target = recycle_path(p)
        if os.path.lexists(target):
            base, ext = os.path.splitext(target)
            target = f"{base}.{int(time.time())}{ext}"
        try:
            os.makedirs(os.path.dirname(target), exist_ok=True)
            os.rename(p, target)
            res["done"] += 1
            gone.add(p)
        except OSError as e:
            res["failed"].append([p, str(e)])
    remove_items(gone)
    return res


# ---------- http ----------

PAGE_FILE = Path(__file__).parent / "index.html"


class H(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def handle(self):
        # the browser cancels thumbnail/file loads as you scroll - not an error worth logging
        try:
            super().handle()
        except (BrokenPipeError, ConnectionResetError):
            pass

    def send(self, code, body, ctype="application/json"):
        if isinstance(body, (dict, list)):
            body = json.dumps(body).encode()
        elif isinstance(body, str):
            body = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store" if ctype.startswith(("application/json", "text/html", "image/svg")) else "max-age=86400")
        self.end_headers()
        self.wfile.write(body)

    def send_file(self, p, ctype):
        """Stream a file in chunks (videos can be GBs) instead of reading it into memory."""
        size = os.path.getsize(p)
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(size))
        self.send_header("Cache-Control", "max-age=86400")
        self.end_headers()
        with open(p, "rb") as f:
            shutil.copyfileobj(f, self.wfile, 1 << 20)

    def do_GET(self):
        u = urlparse(self.path)
        q = parse_qs(u.query)
        if u.path == "/":
            return self.send(200, PAGE_FILE.read_text(), "text/html; charset=utf-8")
        if u.path == "/api/job":
            since = int(q.get("since", ["0"])[0] or 0)
            with state_lock:
                j = {k: job[k] for k in ("kind", "total", "done", "running", "result")}
                j["log"] = job["log"][since:]
                j["next"] = len(job["log"])
            return self.send(200, j)
        if u.path == "/api/status":
            local_stale()
            since = int(q.get("since", ["0"])[0] or 0)
            with state_lock:
                s = {k: v for k, v in state.items() if k not in ("partial", "owner", "items")}
                if state["running"]:
                    s["items"], s["partial_n"] = state["partial"][since:], len(state["partial"])
                    s["local"] = bool(state.get("owner"))
                else:
                    s["items"] = state["items"]
            ks = key_state.get(ACTIVE)
            if ACTIVE and (not ks or (not ks["ok"] and time.time() - ks["at"] > 30)):
                check_key(ACTIVE)  # e.g. Immich was still starting when PhotoCopy came up
                ks = key_state.get(ACTIVE)
            s["upload"] = can_upload()
            s["key"] = {"ok": bool(ks and ks["ok"]), "msg": ks["msg"] if ks else "no API key"}
            s["accounts"] = [{"name": n, "who": key_state.get(n, {}).get("msg", ""), "ok": key_state.get(n, {}).get("ok", False),
                              "upload": n not in NO_UPLOAD, "active": n == ACTIVE} for n in KEYS]
            return self.send(200, s)
        if u.path == "/twin":  # immich's thumbnail - only once Upgrade has fetched it, never fetched here
            aid = q.get("id", [""])[0]
            # big: immich's preview for the A/B view - fetched only once Compare has fetched the thumbnail
            if q.get("big") and twin_thumb(aid, fetch=False) is not None:
                try:
                    data = twin_thumb(aid, size="preview")
                except Exception:
                    data = twin_thumb(aid, fetch=False)
            else:
                data = twin_thumb(aid, fetch=False)
            if data is None:
                return self.send(404, {"error": "not fetched"})
            ct = "image/webp" if data[8:12] == b"WEBP" else "image/jpeg"
            return self.send(200, data, ct)
        if u.path in ("/thumb", "/file", "/preview"):
            p = q.get("p", [""])[0]
            with state_lock:
                ok = p in known
            if not ok or not os.path.isfile(p):
                return self.send(404, {"error": "unknown file"})
            if u.path == "/thumb":
                data, ct = thumb_bytes(p)
                return self.send(200, data, ct)
            if u.path == "/preview":  # a video the browser couldn't play, as H.264 MP4
                out = nas_preview(p) if Path(p).suffix.lower() in VIDEO else None
                if out is None:
                    return self.send(415, {"error": "couldn't make a preview"})
                return self.send_file(str(out), "video/mp4")
            ext = Path(p).suffix.lower()
            if ext in RAW:
                data, ct = thumb_bytes(p)
                return self.send(200, data, ct)
            if ext in IMAGE:
                v = view_bytes(p)
                if v is not None:
                    return self.send(200, v, "image/jpeg")
            ct = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png", ".gif": "image/gif",
                  ".webp": "image/webp", ".mp4": "video/mp4", ".mov": "video/quicktime",
                  ".m4v": "video/mp4"}.get(ext, "application/octet-stream")
            return self.send_file(p, ct)
        if u.path == "/api/ls":
            p = q.get("p", [""])[0]
            p = os.path.realpath(p) if p else ""
            if not p or not root_of(p) or not os.path.isdir(p):
                if len(ROOTS) == 1:
                    p = ROOTS[0]
                else:  # top level: list the roots themselves
                    return self.send(200, {"path": "/", "parent": "", "top": True,
                                           "dirs": [r.lstrip("/") for r in ROOTS if os.path.isdir(r)]})
            try:
                dirs = sorted(d for d in os.listdir(p) if os.path.isdir(os.path.join(p, d))
                              and not d.startswith(".") and d not in SKIP_DIRS)
            except OSError:
                dirs = []
            parent = os.path.dirname(p) if p not in ROOTS else ("/" if len(ROOTS) > 1 else "")
            return self.send(200, {"path": p, "parent": parent,
                                   "dirs": dirs})
        self.send(404, {"error": "not found"})

    def do_POST(self):
        global ACTIVE
        n = int(self.headers.get("Content-Length", 0))
        u = urlparse(self.path)
        if u.path == "/api/compare1":  # one NAS file, for the viewer
            self.rfile.read(n)
            try:
                return self.send(200, compare_one(parse_qs(u.query).get("p", [""])[0]))
            except Exception as e:
                return self.send(200, {"error": str(e)})
        if u.path == "/api/local/compare":  # the browser's thumbnail of a local file
            q = parse_qs(u.query)
            data = self.rfile.read(n) if 0 < n < 8 << 20 else b""
            if not data:
                return self.send(400, {"error": "no thumbnail"})
            try:
                r = local_compare(q.get("p", [""])[0], data, int(q.get("w", ["0"])[0] or 0), int(q.get("h", ["0"])[0] or 0))
            except Exception as e:
                return self.send(200, {"error": str(e)})
            return self.send(200, r)
        if u.path in ("/api/local/still", "/api/local/preview"):  # raw file bytes from this computer
            ext = Path(parse_qs(u.query).get("p", [""])[0]).suffix.lower()
            data = local_media(self.rfile, n, ext, "still" if u.path.endswith("still") else "preview")
            if data is None:
                return self.send(415, {"error": "couldn't make a preview"})
            return self.send(200, data, "image/jpeg" if u.path.endswith("still") else "video/mp4")
        if u.path == "/api/local/upload":  # raw file bytes, not JSON
            if not can_upload():
                self.rfile.read(n)
                return self.send(400, {"error": f"Upload is off for {ACTIVE or 'this account'}"})
            with state_lock:
                busy = state["running"] or job["running"]
            if busy:
                self.rfile.read(n)
                return self.send(409, {"error": "Wait for the scan / job to finish"})
            return self.send(200, local_upload(parse_qs(u.query).get("p", [""])[0], self.rfile, n))
        body = json.loads(self.rfile.read(n) or b"{}")
        if u.path == "/api/account":
            n = _name(body.get("name"))
            if not n:
                return self.send(400, {"error": "Unknown account"})
            with state_lock:
                if state["running"] or job["running"]:
                    return self.send(409, {"error": "Wait for the scan / job to finish"})
                ACTIVE = n
                state.update(items=[], account=key_state.get(n, {}).get("msg", ""), phase="idle", done=0, total=0)
            try:
                _active_file.write_text(n)
            except OSError:
                pass
            check_key(n)
            return self.send(200, {"ok": True})
        if u.path == "/api/mkdir":
            parent = os.path.realpath(body.get("parent", ""))
            name = (body.get("name") or "").strip()
            if not name or name in (".", "..") or "/" in name or name.startswith(".") or name == "#recycle":
                return self.send(400, {"error": "Not a valid folder name"})
            if not root_of(parent) or not os.path.isdir(parent):
                return self.send(400, {"error": f"Not a folder under {', '.join(ROOTS)}"})
            if parent in ROOTS:
                return self.send(400, {"error": "Make new folders inside a share, not at the top level"})
            for b in BLOCKED_DEST:
                if under(parent, b):
                    return self.send(400, {"error": f"Folders can't be created under {b}"})
            target = os.path.join(parent, name)
            if os.path.lexists(target):
                return self.send(409, {"error": "Already exists"})
            try:
                os.mkdir(target)
                st = os.stat(parent)
                os.chown(target, st.st_uid, st.st_gid)
            except OSError as e:
                return self.send(500, {"error": str(e)})
            return self.send(200, {"path": target})
        if u.path == "/api/scan":
            root = os.path.realpath(body.get("root", ""))
            if not root_of(root) or not os.path.isdir(root):
                return self.send(400, {"error": f"Not a folder under {', '.join(ROOTS)}: {root}"})
            with state_lock:
                if state["running"]:
                    return self.send(409, {"error": "A scan is already running"})
                if job["running"]:
                    return self.send(409, {"error": f"Wait for the {job['kind']} job to finish"})
                state["running"] = True
            ex = [e.strip() for e in body.get("excludes", []) if e.strip()]
            threading.Thread(target=scan, args=(root, ex, bool(body.get("quick"))), daemon=True).start()
            return self.send(200, {"ok": True})
        if u.path == "/api/local":
            with state_lock:
                if state["running"] or job["running"]:
                    return self.send(409, {"error": "Wait for the scan / job to finish"})
            try:
                local_scan(body.get("folder", ""), body.get("files") or [])
            except Exception as e:
                traceback.print_exc()
                return self.send(500, {"error": str(e)})
            return self.send(200, {"ok": True})
        if u.path == "/api/local/start":
            try:
                r = local_start(body.get("folder", ""), body.get("total", 0), bool(body.get("quick")))
            except Exception as e:
                traceback.print_exc()
                return self.send(500, {"error": str(e)})
            return self.send(409 if r.get("error") else 200, r)
        if u.path == "/api/local/batch":
            r = local_batch(body.get("token", ""), body.get("files") or [], body.get("done", 0), body.get("cur", ""), body.get("bytes", 0))
            return self.send(409 if r.get("error") else 200, r)
        if u.path == "/api/local/end":
            r = local_end(body.get("token", ""), bool(body.get("cancel")), bool(body.get("keep")))
            return self.send(409 if r.get("error") else 200, r)
        if u.path == "/api/local/finish":
            return self.send(200, local_finish(body.get("created") or [], body.get("done") or [],
                                               body.get("descriptor", ""), bool(body.get("albums"))))
        if u.path == "/api/stop":
            set_progress(cancel=True)
            with state_lock:
                job["cancel"] = True
            return self.send(200, {"ok": True})
        if u.path in ("/api/copy", "/api/move", "/api/upload", "/api/recycle", "/api/upgrade", "/api/delete", "/api/compare"):
            with state_lock:
                root = state["root"]
                busy = state["running"]
            if busy or not root:
                return self.send(409, {"error": "No finished scan"})
            paths = body.get("paths", [])
            kind = u.path.rsplit("/", 1)[1]
            if kind in ("upload", "upgrade") and not can_upload():
                return self.send(400, {"error": f"Upload is off for {ACTIVE or 'this account'}"})
            if kind in ("copy", "move"):
                fn, args = copy_files, (paths, body.get("dest", ""), bool(body.get("keep_tree")), root, kind == "move")
            elif kind == "upgrade":
                fn, args = upgrade_files, (paths, body.get("descriptor", ""), bool(body.get("delete_after")),
                                           body.get("approved") or [], body.get("forced") or [])
            elif kind == "compare":
                fn, args = fetch_pictures, (paths,)
            elif kind == "upload":
                fn, args = upload_files, (paths, body.get("descriptor", ""), bool(body.get("albums")), root, bool(body.get("delete_after")))
            elif kind == "delete":
                fn, args = recycle_files, (paths, False, "delete")
            else:
                fn, args = recycle_files, (paths, True, "recycle")
            with state_lock:
                if job["running"]:
                    return self.send(409, {"error": f"A {job['kind']} job is already running"})
                job.update(kind=kind, total=len(paths), done=0, running=True, cancel=False, log=[], result=None)
            threading.Thread(target=run_job, args=(kind, fn, *args), daemon=True).start()
            return self.send(200, {"started": True, "total": len(paths)})
        self.send(404, {"error": "not found"})


if __name__ == "__main__":
    import signal
    signal.signal(signal.SIGTERM, lambda *_: os._exit(0))  # PID 1 ignores SIGTERM by default -> exit 137 on stop
    CACHE.mkdir(parents=True, exist_ok=True)
    shutil.rmtree(CACHE / "local", ignore_errors=True)  # temp copies of local uploads left by a crash
    check_key()
    for n, st in key_state.items():
        print(f"Immich key {n}: {'OK - ' if st['ok'] else ''}{st['msg']}{' (no upload)' if n in NO_UPLOAD else ''}", flush=True)
    print(f"PhotoCopy on :{PORT}, roots {', '.join(ROOTS)}, active account {ACTIVE or 'none'}", flush=True)
    ThreadingHTTPServer(("0.0.0.0", PORT), H).serve_forever()
