// A fast drop-in for makefun-diff 1.0.0: the same patch, byte for byte,
// computed by the same rule the house baseline states in its header
// (common prefix, then common suffix, then Myers's greedy search with
// the deletion winning every tie, no pruned edge diagonal), but with
// the search run over interned line ids in flat typed arrays instead
// of the baseline's per-step path objects, so the hot loop allocates
// nothing and compares integers instead of strings.
//
// run(input) takes { old, new }, two texts, and returns makefun-diff's
// patch of them as one string. Nothing is kept from one case to the
// next: every call tokenizes and interns its own texts fresh.

/** The patch's first word. */
const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** Run kinds: kept, deleted, inserted. */
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines, each with its "\n" (the last one without, when the
 *  text does not end in one). The empty text has no lines. */
function splitLines(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const cut = text.indexOf('\n', start);
    if (cut === -1) break;
    lines.push(text.slice(start, cut + 1));
    start = cut + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/** One line as the patch writes it: its op, the line, a newline, and
 *  "%" on a line of its own when the line had none. */
function written(op, line) {
  return line.charCodeAt(line.length - 1) === 10 ? op + line : op + line + '\n%\n';
}

/**
 * The runs of the edit script of the middle lines (ids A[ao .. ao+n)
 * into B[bo .. bo+m)): [{ kind, count }], in order, by the header's
 * rule. A is the old text's ids, B the new text's, n and m their
 * middle lengths. Positions are counts of lines consumed, so a point
 * is (x, y) with diagonal k = x - y.
 *
 * Forward pass: for d = 0, 1, 2, ... and each diagonal k, the furthest
 * point a path of d edits reaches on k is one old line past the
 * (d-1)-point on k-1 (a deletion) or one new line past the (d-1)-point
 * on k+1 (an insertion), whichever lies further into the old text,
 * the deletion when both reach the same point; a move past either
 * text's end is no candidate, and no edge diagonal is pruned. From
 * that point the path follows every run of equal lines as far as it
 * goes. The first path to reach both ends is the script.
 *
 * The furthest x of every (d, k) is kept (packed: level d holds one
 * entry per diagonal, x + 1, 0 meaning that diagonal is dead), and the
 * script is recovered by walking back down the levels with the same
 * rule that chose each step forward.
 */
function editRuns(A, ao, n, B, bo, m) {
  if (n === 0 && m === 0) return [];
  const levels = [];
  // d = 0: the opening run of equal lines.
  let x = 0;
  let y = 0;
  while (x < n && y < m && A[ao + x] === B[bo + y]) {
    x++;
    y++;
  }
  const first = new Int32Array(1);
  first[0] = x + 1;
  levels.push(first);
  if (x === n && y === m) return x > 0 ? [{ kind: KEEP, count: x }] : [];

  let dist = -1;
  let lastK = 0;
  for (let d = 1; ; d++) {
    const prev = levels[d - 1];
    const cur = new Int32Array(d + 1);
    let done = false;
    for (let k = -d; k <= d; k += 2) {
      const j = (k + d) >> 1;
      // Deletion's candidate: the (d-1)-point on k-1, at packed index j-1.
      let canDel = false;
      let xDel = 0;
      if (j - 1 >= 0) {
        const c = prev[j - 1];
        if (c !== 0) {
          const xp = c - 1;
          if (xp < n) {
            canDel = true;
            xDel = xp;
          }
        }
      }
      // Insertion's candidate: the (d-1)-point on k+1, at packed index j.
      let canIns = false;
      let xIns = 0;
      if (j < prev.length) {
        const c = prev[j];
        if (c !== 0) {
          const xp = c - 1;
          if (xp - k <= m) {
            canIns = true;
            xIns = xp;
          }
        }
      }
      if (!canDel && !canIns) continue;
      // The deletion when it reaches at least as far into the old text.
      let x0;
      let y0;
      if (canDel && (!canIns || xDel + 1 >= xIns)) {
        x0 = xDel + 1;
        y0 = x0 - k;
      } else {
        x0 = xIns;
        y0 = x0 - k;
      }
      while (x0 < n && y0 < m && A[ao + x0] === B[bo + y0]) {
        x0++;
        y0++;
      }
      cur[j] = x0 + 1;
      if (x0 === n && y0 === m) {
        dist = d;
        lastK = k;
        done = true;
        break;
      }
    }
    levels.push(cur);
    if (done) break;
    if (d > n + m) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  // Walk back from (dist, lastK): at each level the step that chose
  // this point, then the run of equal lines that led into it.
  const rev = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const top = rev[rev.length - 1];
    if (top !== undefined && top.kind === kind) top.count += count;
    else rev.push({ kind, count });
  };
  let cx = levels[dist][(lastK + dist) >> 1] - 1;
  let ck = lastK;
  for (let d = dist; d > 0; d--) {
    const prev = levels[d - 1];
    const j = (ck + d) >> 1;
    let canDel = false;
    let canIns = false;
    let xDel = 0;
    let xIns = 0;
    if (j - 1 >= 0) {
      const c = prev[j - 1];
      if (c !== 0) {
        const xp = c - 1;
        if (xp < n) {
          canDel = true;
          xDel = xp;
        }
      }
    }
    if (j < prev.length) {
      const c = prev[j];
      if (c !== 0) {
        const xp = c - 1;
        if (xp - ck <= m) {
          canIns = true;
          xIns = xp;
        }
      }
    }
    let x0;
    let y0;
    let isDel;
    if (canDel && (!canIns || xDel + 1 >= xIns)) {
      x0 = xDel + 1;
      y0 = x0 - ck;
      isDel = true;
    } else {
      x0 = xIns;
      y0 = x0 - ck;
      isDel = false;
    }
    push(KEEP, cx - x0);
    if (isDel) push(DELETE, 1);
    else push(INSERT, 1);
    if (isDel) {
      cx = xDel;
      ck = ck - 1;
    } else {
      cx = xIns;
      ck = ck + 1;
    }
  }
  push(KEEP, cx);
  rev.reverse();
  return rev;
}

/** make.fun's own patch of input.old into input.new (the header). */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = splitLines(input.old);
  const b = splitLines(input.new);
  const n = a.length;
  const m = b.length;

  // Intern every line to a small integer id, shared by both texts,
  // so the search compares ids and never re-reads a line's text.
  const ids = new Map();
  const ai = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = a[i];
    let id = ids.get(s);
    if (id === undefined) {
      id = ids.size;
      ids.set(s, id);
    }
    ai[i] = id;
  }
  const bi = new Int32Array(m);
  for (let i = 0; i < m; i++) {
    const s = b[i];
    let id = ids.get(s);
    if (id === undefined) {
      id = ids.size;
      ids.set(s, id);
    }
    bi[i] = id;
  }

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && ai[prefix] === bi[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && ai[n - 1 - suffix] === bi[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(ai, prefix, n - prefix - suffix, bi, prefix, m - prefix - suffix));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions
  // between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
