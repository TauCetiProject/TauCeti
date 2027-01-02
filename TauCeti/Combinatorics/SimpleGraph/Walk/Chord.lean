/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chordless paths and chordless cycles

A walk is chordless (`SimpleGraph.Walk.IsChordless`) when every edge of the graph between two of
its vertices is an edge of the walk. This file relates chordless walks to shortest walks and to
induced cycle graphs.

* A shortest walk between two vertices is chordless, so two reachable vertices are joined by a
  chordless path, and a walk inside a set of vertices can be replaced by a chordless path inside
  the same set.
* A chordless cycle of length `n` spans an induced copy of `cycleGraph n`: its vertices, in order,
  give an embedding of `cycleGraph n` that preserves and reflects adjacency. Conversely, for
  `n ≥ 3` every induced copy carries a cycle of length `n` whose walk spans an induced subgraph.

These are the two facts that turn chordless cycles built from paths into induced cycle graphs, as
in the theory of chordal graphs.

## Main results

* `SimpleGraph.Walk.le_add_one_of_length_eq_dist`: on a shortest walk, a vertex adjacent to the
  vertex at position `i` lies at a position at most `i + 1`.
* `SimpleGraph.Walk.isChordless_of_length_eq_dist`: a shortest walk is chordless.
* `SimpleGraph.Reachable.exists_isPath_isChordless`: reachable vertices are joined by a chordless
  path.
* `SimpleGraph.Walk.exists_isPath_isChordless_of_forall_mem_support`: the same inside a vertex set.
* `SimpleGraph.Walk.IsChordless.of_isSubwalk`: a contiguous subwalk of a chordless path is
  chordless.
* `SimpleGraph.Walk.isChordless_rotate_iff`: a change of starting vertex preserves and reflects
  chordlessness of a closed walk.
* `SimpleGraph.Walk.IsChordless.append_of_forall_mem_support`: two chordless walks with no edges
  between their private parts append to a chordless walk.
* `SimpleGraph.Walk.IsChordless.adj_getVert_iff`: the vertices of a chordless cycle of length `n`
  are adjacent exactly when their positions are adjacent in `cycleGraph n`.
* `SimpleGraph.Walk.IsChordless.cycleGraph_isIndContained`: a chordless cycle of length `n` gives an
  induced copy of `cycleGraph n`.
* `SimpleGraph.cycleGraph_isIndContained_iff` shows that for `n ≥ 3`, a graph contains an induced
  copy of `cycleGraph n` exactly when it has a cycle of length `n` that spans an induced subgraph.

## Implementation notes

The embedding in `SimpleGraph.Walk.IsChordless.cycleGraph_isIndContained` is the one Mathlib's
`SimpleGraph.cycleGraph_isContained_iff` builds for a cycle, and the proof that it preserves
adjacency follows that proof; chordlessness is what makes it reflect adjacency as well.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

namespace Walk

/-- In a shortest walk, a vertex adjacent to the vertex at position `i` lies at a position at most
`i + 1`: otherwise the edge would shortcut the walk. -/
theorem le_add_one_of_length_eq_dist {p : G.Walk u v} (hp : p.length = G.dist u v)
    {i j : ℕ} (hj : j ≤ p.length) (h : G.Adj (p.getVert i) (p.getVert j)) : j ≤ i + 1 := by
  have := G.dist_le ((p.take i).append (cons h (p.drop j)))
  simp only [length_append, take_length, length_cons, drop_length] at this
  lia

/-- A shortest walk between two vertices is chordless. -/
theorem isChordless_of_length_eq_dist (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.IsChordless := by
  rw [isChordless_iff_forall_mem_edges]
  intro u' v' hu hv h
  obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.1 hu
  obtain ⟨j, rfl, hj⟩ := mem_support_iff_exists_getVert.1 hv
  have hij := le_add_one_of_length_eq_dist hp hj h
  have hji := le_add_one_of_length_eq_dist hp hi h.symm
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact p.mk_mem_edges_iff_exists.2 ⟨i, by lia, by rw [show i + 1 = j by lia]⟩
  · exact absurd rfl h.ne
  · exact p.mk_mem_edges_iff_exists.2 ⟨j, by lia, by rw [show j + 1 = i by lia, Sym2.eq_swap]⟩

end Walk

/-- Two reachable vertices are joined by a chordless path. -/
theorem Reachable.exists_isPath_isChordless (h : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.IsChordless := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact ⟨p, p.isPath_of_length_eq_dist hp, p.isChordless_of_length_eq_dist hp⟩

namespace Walk

/-- Two vertices joined by a walk inside a set `s` of vertices are joined by a chordless path inside
`s`. -/
theorem exists_isPath_isChordless_of_forall_mem_support (p : G.Walk u v) {s : Set V}
    (hp : ∀ w ∈ p.support, w ∈ s) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.IsChordless ∧ ∀ w ∈ q.support, w ∈ s := by
  obtain ⟨q, hq, hqc⟩ := Reachable.exists_isPath_isChordless ⟨p.induce s hp⟩
  refine ⟨q.map (Embedding.induce s).toHom, hq.map Subtype.val_injective,
    hqc.map (Embedding.induce s), fun w hw ↦ ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ((q.support_map _) ▸ hw)
  exact x.property

/-- The reverse of a chordless walk is chordless. -/
theorem IsChordless.reverse {p : G.Walk u v} (hp : p.IsChordless) : p.reverse.IsChordless := by
  rw [isChordless_iff_forall_mem_edges] at hp ⊢
  intro a b ha hb hab
  rw [support_reverse, List.mem_reverse] at ha hb
  rw [edges_reverse, List.mem_reverse]
  exact hp ha hb hab

@[simp]
theorem isChordless_reverse {p : G.Walk u v} : p.reverse.IsChordless ↔ p.IsChordless :=
  ⟨fun h ↦ by simpa using h.reverse, IsChordless.reverse⟩

/-- A closed walk is chordless exactly when the same walk started at another of its vertices is
chordless. -/
@[simp]
theorem isChordless_rotate_iff [DecidableEq V] {c : G.Walk u u} (h : v ∈ c.support) :
    (c.rotate v h).IsChordless ↔ c.IsChordless := by
  simp [isChordless_iff_forall_mem_edges, (c.rotate_edges v h).perm.mem_iff]

/-- If `p` followed by `q` is a chordless path, then `p` is chordless. -/
theorem IsChordless.of_append_left {w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hpq : (p.append q).IsPath) (hc : (p.append q).IsChordless) : p.IsChordless := by
  rw [isChordless_iff_forall_mem_edges] at hc ⊢
  intro a b ha hb hab
  have hjunction {x : V} (hxp : x ∈ p.support) (hxq : x ∈ q.support) : x = v := by
    by_contra hxv
    exact hpq.ne_of_mem_support_of_append hxv hxp hxq rfl
  have h := hc (by simp [ha]) (by simp [hb]) hab
  rw [edges_append, List.mem_append] at h
  rcases h with h | h
  · exact h
  · have hav := hjunction ha (q.fst_mem_support_of_mem_edges h)
    have hbv := hjunction hb (q.snd_mem_support_of_mem_edges h)
    exact absurd (hav.trans hbv.symm) hab.ne

/-- If `p` followed by `q` is a chordless path, then `q` is chordless. -/
theorem IsChordless.of_append_right {w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hpq : (p.append q).IsPath) (hc : (p.append q).IsChordless) : q.IsChordless := by
  rw [← isChordless_reverse]
  rw [← isPath_reverse_iff, reverse_append] at hpq
  rw [← isChordless_reverse, reverse_append] at hc
  exact hc.of_append_left hpq

/-- A contiguous subwalk of a chordless path is chordless. -/
theorem IsChordless.of_isSubwalk {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (hq : q.IsPath) (hc : q.IsChordless) (h : p.IsSubwalk q) : p.IsChordless := by
  obtain ⟨ru, rv, rfl⟩ := h
  exact (hc.of_append_left hq).of_append_right hq.of_append_left

/-- Two chordless walks `P` from `x` to `y` and `Q` from `y` to `z` append to a chordless walk
when each vertex of `P` lies on `Q` or in `A`, each vertex of `Q` lies on `P` or in `B`, and no
edge joins `A` to `B`. -/
theorem IsChordless.append_of_forall_mem_support {A B : Set V} {x y z : V} {P : G.Walk x y}
    {Q : G.Walk y z} (hPc : P.IsChordless) (hQc : Q.IsChordless)
    (hAB : ∀ u ∈ A, ∀ w ∈ B, ¬G.Adj u w) (hPA : ∀ v ∈ P.support, v ∈ Q.support ∨ v ∈ A)
    (hQB : ∀ v ∈ Q.support, v ∈ P.support ∨ v ∈ B) : (P.append Q).IsChordless := by
  rw [isChordless_iff_forall_mem_edges]
  intro u w hu hw huw
  rw [edges_append, List.mem_append]
  rw [mem_support_append_iff] at hu hw
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact .inl (hPc.mem_edges hu hw huw)
  · rcases hPA u hu with hu' | hu'
    · exact .inr (hQc.mem_edges hu' hw huw)
    · rcases hQB w hw with hw' | hw'
      · exact .inl (hPc.mem_edges hu hw' huw)
      · exact absurd huw (hAB u hu' w hw')
  · rcases hPA w hw with hw' | hw'
    · exact .inr (hQc.mem_edges hu hw' huw)
    · rcases hQB u hu with hu' | hu'
      · exact .inl (hPc.mem_edges hu' hw huw)
      · exact absurd huw.symm (hAB w hw' u hu')
  · exact .inr (hQc.mem_edges hu hw huw)

/-- Two vertices of a chordless cycle of length `n` are adjacent exactly when their positions are
adjacent in `cycleGraph n`. -/
theorem IsChordless.adj_getVert_iff {p : G.Walk u u} (hc : p.IsChordless) (hp : p.IsCycle)
    (i j : Fin p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ (cycleGraph p.length).Adj i j := by
  have hinj := hp.getVert_injOn'
  have hlen := hp.three_le_length
  have := i.isLt
  have := j.isLt
  have h0 : p.getVert 0 = p.getVert p.length := by simp
  rw [TauCeti.cycleGraph_adj_iff_val (by lia)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- an adjacency between two vertices of the cycle is one of its edges, by chordlessness
    obtain ⟨k, hk, hkij⟩ := p.mk_mem_edges_iff_exists.1
      (hc.mem_edges (p.getVert_mem_support _) (p.getVert_mem_support _) h)
    -- the edge at position `k` ends at position `k + 1`, or at `0` if it closes the cycle
    obtain ⟨l, hl, hkl, hl'⟩ : ∃ l < p.length,
        p.getVert (k + 1) = p.getVert l ∧ (l = k + 1 ∨ l = 0 ∧ k + 1 = p.length) := by
      rcases Nat.lt_or_ge (k + 1) p.length with h1 | h1
      · exact ⟨k + 1, h1, rfl, .inl rfl⟩
      · exact ⟨0, by lia, by rw [h0, show k + 1 = p.length by lia], .inr ⟨rfl, by lia⟩⟩
    rw [hkl, Sym2.eq_iff] at hkij
    have : k = i ∧ l = j ∨ k = j ∧ l = i :=
      hkij.imp (fun h ↦ ⟨hinj hk i.isLt h.1, hinj hl j.isLt h.2⟩)
        (fun h ↦ ⟨hinj hk j.isLt h.1, hinj hl i.isLt h.2⟩)
    lia
  · -- consecutive vertices of the cycle, including the last and the first, are adjacent
    rcases h with h | h | ⟨hi, hj⟩ | ⟨hj, hi⟩
    · rw [h]; exact p.adj_getVert_succ (by lia)
    · rw [h]; exact (p.adj_getVert_succ (by lia)).symm
    · simpa [hi, hj] using (p.adj_getVert_succ (i := j) (by lia)).symm
    · simpa [hi, hj] using p.adj_getVert_succ (i := i) (by lia)

/-- **A chordless cycle is an induced cycle graph.** If `p` is a chordless cycle of length `n`,
then listing its vertices in order embeds `cycleGraph n` into `G` as an induced subgraph. -/
theorem IsChordless.cycleGraph_isIndContained {p : G.Walk u u} (hc : p.IsChordless)
    (hp : p.IsCycle) : cycleGraph p.length ⊴ G :=
  ⟨⟨⟨fun i : Fin p.length ↦ p.getVert i,
    fun i j h ↦ Fin.ext (hp.getVert_injOn' i.isLt j.isLt h)⟩, hc.adj_getVert_iff hp _ _⟩⟩

end Walk

/-- For `n ≥ 3`, an induced copy of the cycle graph is equivalent to a cycle of length `n`
whose walk spans an induced subgraph. This includes triangles. -/
theorem cycleGraph_isIndContained_iff {n : ℕ} (hn : 3 ≤ n) :
    cycleGraph n ⊴ G ↔ ∃ (u : V) (p : G.Walk u u),
      p.IsCycle ∧ p.toSubgraph.IsInduced ∧ p.length = n := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rintro ⟨f⟩
    exact ⟨_, (cycleGraph.cycle k).map f.toHom, cycleGraph.isCycle_cycle.map f.injective,
      Walk.isInduced_toSubgraph.2 (cycleGraph.isEulerian_cycle.isChordless.map f), by simp⟩
  · rintro ⟨u, p, hp, hind, rfl⟩
    exact (Walk.isInduced_toSubgraph.1 hind).cycleGraph_isIndContained hp

end SimpleGraph
