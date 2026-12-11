/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Augmenting paths and Berge's theorem

An *augmenting path* for a matching `M` of a simple graph `G` is a path between two distinct
vertices that `M` leaves unmatched, whose edges lie alternately outside and inside `M`. Exchanging
the edges of such a path in and out of `M` gives a matching with one more edge. Berge's theorem
says that on a finite vertex type this is the only obstruction: a matching is a maximum matching
exactly when it has no augmenting path.

The exchange is the *edge symmetric difference* `M.symmDiffEdges N` of two subgraphs, whose edges
are those lying in exactly one of `M` and `N`, and whose vertices are the vertices of those edges.
If `M` is a matching, `N` alternates with respect to `M` (Mathlib's `SimpleGraph.IsAlternating`),
and every vertex of `M` with an `N`-edge outside `M` has a second `N`-edge, then
`M.symmDiffEdges N` is again a matching. In particular exchanging a path that alternates with
respect to `M` gives a matching when each end of the path is missed by `M` or joined to the path by
an edge of `M`; the ends of the first kind are added to the vertices of the matching, and those of
the second kind are removed.

For the converse half of Berge's theorem, let `M'` be a matching with more vertices than `M`, and
let `x` be a vertex of `M'` missed by `M`. In the edge symmetric difference of `M` and `M'` every
vertex has at most one edge of each matching, so a path in it ending at `x` that cannot be
extended at its other end alternates between the two matchings. Its other end `z` is either
missed by `M`, and the path is augmenting for `M`, or matched by `M` and missed by `M'`. In the
second case exchanging the path in `M'` gives a matching with as many vertices as `M'` that shares
one more vertex with `M`, and an induction on the number of vertices of `M'` missed by `M`
concludes.

## Main definitions

* `SimpleGraph.Subgraph.IsAugmentingPath M p`: the walk `p` is an augmenting path for `M`.

## Main results

* `SimpleGraph.Subgraph.IsMatching.symmDiffEdges`: exchanging an alternating subgraph in a
  matching gives a matching.
* `SimpleGraph.Subgraph.IsMatching.symmDiffEdges_toSubgraph`: exchanging an alternating path whose
  ends are each missed by the matching or joined to the path by a matching edge gives a matching;
  `SimpleGraph.Subgraph.IsMatching.verts_symmDiffEdges_toSubgraph` computes its vertices when one
  end is missed and the other is joined to the path by a matching edge.
* `SimpleGraph.Subgraph.isAugmentingPath_iff_isAlternating`: a path between distinct unmatched
  vertices is augmenting exactly when its edges alternate with respect to `M`.
* `SimpleGraph.Subgraph.IsAugmentingPath.verts_symmDiffEdges` and
  `SimpleGraph.Subgraph.IsAugmentingPath.encard_edgeSet_symmDiffEdges`: exchanging an augmenting
  path adds its two ends to the matched vertices and one edge to the matching.
* `SimpleGraph.Subgraph.IsMatching.exists_isAugmentingPath_or_exists_isMatching`: on a finite
  vertex type, for matchings `M` and `N` and a vertex `x` of `N` missed by `M`, either `M` has an
  augmenting path ending at `x`, or `x` can be exchanged in `N` for a vertex of `M` missed by `N`.
* `SimpleGraph.Subgraph.IsMatching.exists_isAugmentingPath_of_ncard_verts_lt`: on a finite vertex
  type, a matching with fewer vertices than another matching has an augmenting path.
* `SimpleGraph.Subgraph.isMaximumMatching_iff_forall_not_isAugmentingPath`: **Berge's theorem**.
* `SimpleGraph.Subgraph.IsMaximumMatching.exists_exchange` and
  `SimpleGraph.Subgraph.IsMaximumMatching.exists_sdiff_subset`: in a finite graph, trading an edge
  of a maximum matching `N` for an adjacent edge at a vertex missed by `N` gives a maximum matching;
  repeating this, for any maximum matching `M` and vertex `t` missed by `N`, some maximum matching
  misses `t` and matches every other vertex of `M`.

## References

* C. Berge, *Two theorems in graph theory*, Proc. Natl. Acad. Sci. USA 43 (1957), 842–844.
* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes (2017), §3.2, (6) and (7),
  and Theorem 3.2, pp. 40–41.
-/

public section

open Function Set

open scoped symmDiff

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Subgraph

variable {M N : G.Subgraph} {u v w x : V}

/-! ### Exchanging alternating subgraphs in a matching -/

/-- The edge symmetric difference of two matchings alternates with respect to each of them. -/
theorem IsMatching.isAlternating_symmDiffEdges (hM : M.IsMatching) (hN : N.IsMatching) :
    (M.symmDiffEdges N).spanningCoe.IsAlternating M.spanningCoe := by
  intro v w w' hww' hw hw'
  simp only [spanningCoe_adj, symmDiffEdges_adj, xor_def] at hw hw' ⊢
  refine ⟨fun h h' ↦ hww' (hM.eq_of_adj_left h h'), fun h ↦ ?_⟩
  by_contra h'
  exact hww' (hN.eq_of_adj_left (by tauto) (by tauto))

/-- **The exchange lemma.** If `M` is a matching, `N` alternates with respect to `M`, and every
vertex of `M` with an edge of `N` outside `M` lies on a second edge of `N`, then the edge symmetric
difference of `M` and `N` is a matching. -/
theorem IsMatching.symmDiffEdges (hM : M.IsMatching)
    (halt : N.spanningCoe.IsAlternating M.spanningCoe)
    (hend : ∀ ⦃v w⦄, N.Adj v w → ¬M.Adj v w → v ∈ M.verts → ∃ w', w' ≠ w ∧ N.Adj v w') :
    (M.symmDiffEdges N).IsMatching := by
  -- An edge of `M` outside `N` and an edge of `N` outside `M` never meet.
  have hmixed : ∀ ⦃v w w'⦄, M.Adj v w → ¬N.Adj v w → N.Adj v w' → ¬M.Adj v w' → False := by
    intro v w w' hMw hNw hNw' hMw'
    obtain ⟨w'', hne, hNw''⟩ := hend hNw' hMw' hMw.fst_mem
    have := halt.subgraph_adj_iff_not_adj (Ne.symm hne) hNw' hNw''
    have hMw'' : M.Adj v w'' := by tauto
    exact hNw (hM.eq_of_adj_left hMw'' hMw ▸ hNw'')
  intro v hv
  obtain ⟨w, hw⟩ := mem_verts_symmDiffEdges.mp hv
  refine ⟨w, symmDiffEdges_adj.mpr hw, fun w' hw' ↦ ?_⟩
  simp only [symmDiffEdges_adj, xor_def] at hw hw'
  rcases hw with ⟨hMw, hNw⟩ | ⟨hNw, hMw⟩ <;> rcases hw' with ⟨hMw', hNw'⟩ | ⟨hNw', hMw'⟩
  · exact hM.eq_of_adj_left hMw' hMw
  · exact (hmixed hMw hNw hNw' hMw').elim
  · exact (hmixed hMw' hNw' hNw hMw).elim
  · by_contra hne
    have := halt.subgraph_adj_iff_not_adj hne hNw' hNw
    tauto

/-- A vertex lying on no edge of `N` is a vertex of the edge symmetric difference of a matching `M`
and `N` exactly when it is a vertex of `M`. -/
theorem IsMatching.mem_verts_symmDiffEdges_of_forall_not_adj (hM : M.IsMatching)
    (hv : ∀ w, ¬N.Adj v w) : v ∈ (M.symmDiffEdges N).verts ↔ v ∈ M.verts := by
  simp only [mem_verts_symmDiffEdges, xor_def]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hw with ⟨hw, _⟩ | ⟨hw, _⟩
    · exact hw.fst_mem
    · exact (hv w hw).elim
  · obtain ⟨w, hw, _⟩ := hM h
    exact ⟨w, .inl ⟨hw, hv w⟩⟩

/-- A vertex with two distinct neighbours in a subgraph `N` alternating with respect to `M` is a
vertex of `M` and of the edge symmetric difference of `M` and `N`. -/
theorem mem_verts_and_mem_verts_symmDiffEdges_of_isAlternating
    (halt : N.spanningCoe.IsAlternating M.spanningCoe) {a b : V} (hab : a ≠ b) (ha : N.Adj v a)
    (hb : N.Adj v b) : v ∈ M.verts ∧ v ∈ (M.symmDiffEdges N).verts := by
  have := halt.subgraph_adj_iff_not_adj hab ha hb
  by_cases hMa : M.Adj v a
  · exact ⟨hMa.fst_mem, mem_verts_symmDiffEdges.mpr ⟨b, xor_def.mpr (.inr ⟨hb, this.mp hMa⟩)⟩⟩
  · exact ⟨(not_not.mp (mt this.mpr hMa)).fst_mem,
      mem_verts_symmDiffEdges.mpr ⟨a, xor_def.mpr (.inr ⟨ha, hMa⟩)⟩⟩

/-- **Exchanging an alternating path.** If `M` is a matching and `p` is a path alternating with
respect to `M` whose ends are each either missed by `M` or joined to the path by an edge of `M`,
then exchanging the edges of `p` in and out of `M` gives a matching. -/
theorem IsMatching.symmDiffEdges_toSubgraph (hM : M.IsMatching) {p : G.Walk u v} (hp : p.IsPath)
    (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe)
    (hu : u ∈ M.verts → M.Adj u p.snd) (hv : v ∈ M.verts → M.Adj v p.penultimate) :
    (M.symmDiffEdges p.toSubgraph).IsMatching := by
  refine hM.symmDiffEdges halt fun x w hxw hMxw hx ↦ ?_
  -- At an end of `p`, the only edge of `p` lies in `M`; an inner vertex has two edges of `p`.
  have hxu : x ≠ u := by
    rintro rfl
    exact hMxw (hp.snd_of_toSubgraph_adj hxw ▸ hu hx)
  have hxv : x ≠ v := by
    rintro rfl
    exact hMxw (hp.penultimate_of_toSubgraph_adj hxw ▸ hv hx)
  obtain ⟨w', hw', hne⟩ :=
    hp.exists_toSubgraph_adj_ne (p.mem_support_of_adj_toSubgraph hxw) hxu hxv w
  exact ⟨w', hne, hw'⟩

/-- A vertex other than the ends of a path alternating with respect to a matching `M` is a vertex
of the edge symmetric difference of `M` and the path exactly when it is a vertex of `M`. -/
theorem IsMatching.mem_verts_symmDiffEdges_toSubgraph_iff (hM : M.IsMatching) {p : G.Walk u v}
    (hp : p.IsPath) (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) (hxu : x ≠ u)
    (hxv : x ≠ v) : x ∈ (M.symmDiffEdges p.toSubgraph).verts ↔ x ∈ M.verts := by
  by_cases hx : x ∈ p.support
  · obtain ⟨a, b, hab, ha, hb⟩ := hp.exists_ne_toSubgraph_adj hx hxu hxv
    have := mem_verts_and_mem_verts_symmDiffEdges_of_isAlternating halt hab ha hb
    exact ⟨fun _ ↦ this.1, fun _ ↦ this.2⟩
  · exact hM.mem_verts_symmDiffEdges_of_forall_not_adj
      fun w hw ↦ hx (p.mem_support_of_adj_toSubgraph hw)

/-- The start of a path between distinct vertices is a vertex of the edge symmetric difference of a
matching `M` and the path exactly when the first edge of the path lies outside `M`. -/
theorem IsMatching.start_mem_verts_symmDiffEdges_toSubgraph_iff (hM : M.IsMatching)
    {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    u ∈ (M.symmDiffEdges p.toSubgraph).verts ↔ ¬M.Adj u p.snd := by
  have hnil : ¬p.Nil := Walk.not_nil_of_ne huv
  simp only [mem_verts_symmDiffEdges, xor_def]
  refine ⟨?_, fun h ↦ ⟨p.snd, .inr ⟨p.toSubgraph_adj_snd hnil, h⟩⟩⟩
  rintro ⟨w, ⟨hMw, hpw⟩ | ⟨hpw, hMw⟩⟩ hMs
  · exact hpw (hM.eq_of_adj_left hMs hMw ▸ p.toSubgraph_adj_snd hnil)
  · exact hMw (hp.snd_of_toSubgraph_adj hpw ▸ hMs)

/-- The end of a path between distinct vertices is a vertex of the edge symmetric difference of a
matching `M` and the path exactly when the last edge of the path lies outside `M`. -/
theorem IsMatching.end_mem_verts_symmDiffEdges_toSubgraph_iff (hM : M.IsMatching)
    {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    v ∈ (M.symmDiffEdges p.toSubgraph).verts ↔ ¬M.Adj v p.penultimate := by
  simpa [Walk.snd_reverse] using
    hM.start_mem_verts_symmDiffEdges_toSubgraph_iff hp.reverse huv.symm

/-- Exchanging in a matching `M` a path from `u` to `v ≠ u` that alternates with respect to `M`,
where `u` is missed by `M` and the last edge of the path lies in `M`, replaces `v` by `u` in the
vertices of `M`. -/
theorem IsMatching.verts_symmDiffEdges_toSubgraph (hM : M.IsMatching) {p : G.Walk u v}
    (hp : p.IsPath) (huv : u ≠ v) (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe)
    (hu : u ∉ M.verts) (hv : M.Adj v p.penultimate) :
    (M.symmDiffEdges p.toSubgraph).verts = insert u (M.verts \ {v}) := by
  ext x
  by_cases hxu : x = u
  · subst hxu
    simpa [hM.start_mem_verts_symmDiffEdges_toSubgraph_iff hp huv] using fun h ↦ hu h.fst_mem
  by_cases hxv : x = v
  · subst hxv
    simp [hM.end_mem_verts_symmDiffEdges_toSubgraph_iff hp huv, hv, hxu]
  simp [hM.mem_verts_symmDiffEdges_toSubgraph_iff hp halt hxu hxv, hxu, hxv]

/-- Exchanging in a matching `M` a path from `u` to `v` that alternates with respect to `M`, whose
first and last edges lie in `M`, removes `u` and `v` from the vertices of `M`. -/
theorem IsMatching.verts_symmDiffEdges_toSubgraph_of_adj (hM : M.IsMatching) {p : G.Walk u v}
    (hp : p.IsPath) (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe)
    (hu : M.Adj u p.snd) (hv : M.Adj v p.penultimate) :
    (M.symmDiffEdges p.toSubgraph).verts = M.verts \ {u, v} := by
  -- A path from `u` to itself is trivial, and its first edge would be a loop.
  have huv : u ≠ v := by
    rintro rfl
    rw [Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hp)] at hu
    exact (M.adj_sub hu).ne rfl
  ext x
  by_cases hxu : x = u
  · subst hxu
    simp [hM.start_mem_verts_symmDiffEdges_toSubgraph_iff hp huv, hu]
  by_cases hxv : x = v
  · subst hxv
    simp [hM.end_mem_verts_symmDiffEdges_toSubgraph_iff hp huv, hv]
  simp [hM.mem_verts_symmDiffEdges_toSubgraph_iff hp halt hxu hxv, hxu, hxv]

/-! ### Augmenting paths -/

/-- A walk `p` from `u` to `v` is an *augmenting path* for `M` if it is a path, its ends are
distinct vertices that `M` leaves unmatched, and for every index `i` its `i`-th edge lies in `M`
exactly when `i` is odd. The first and last edges then lie outside `M`, and the length of `p` is
odd. -/
structure IsAugmentingPath (M : G.Subgraph) {u v : V} (p : G.Walk u v) : Prop where
  isPath : p.IsPath
  ne : u ≠ v
  start_notMem : u ∉ M.verts
  end_notMem : v ∉ M.verts
  adj_getVert_iff : ∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Odd i

/-- The edges of an augmenting path alternate with respect to `M`: at a vertex with two
neighbours along the path, exactly one of the two edges lies in `M`. -/
theorem IsAugmentingPath.isAlternating {p : G.Walk u v} (h : M.IsAugmentingPath p) :
    p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
  intro x a b hab ha hb
  simp only [spanningCoe_adj] at ha hb ⊢
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
    (p.mem_support_of_adj_toSubgraph ha)
  -- The vertex is neither end of the path, since each end has only one neighbour along it.
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp only [Walk.getVert_zero] at ha hb
    exact hab ((h.isPath.snd_of_toSubgraph_adj ha).symm.trans
      (h.isPath.snd_of_toSubgraph_adj hb))
  have hil : i < p.length := by
    refine lt_of_le_of_ne hi ?_
    rintro rfl
    simp only [Walk.getVert_length] at ha hb
    exact hab ((h.isPath.penultimate_of_toSubgraph_adj ha).symm.trans
      (h.isPath.penultimate_of_toSubgraph_adj hb))
  have ha' := (p.toSubgraph.mem_neighborSet _ _).mpr ha
  have hb' := (p.toSubgraph.mem_neighborSet _ _).mpr hb
  rw [h.isPath.neighborSet_toSubgraph_internal hi0 hil] at ha' hb'
  -- Its two neighbours are joined to it by the edges of indices `i - 1` and `i`.
  have hprev : M.Adj (p.getVert i) (p.getVert (i - 1)) ↔ Odd (i - 1) := by
    rw [M.adj_comm, ← h.adj_getVert_iff (i - 1) (by omega), Nat.sub_add_cancel (by omega)]
  have hnext := h.adj_getVert_iff i hil
  have hpar : Odd (i - 1) ↔ ¬Odd i := by
    rw [Nat.odd_sub (by omega)]
    simp
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact (hab rfl).elim
  · rw [hprev, hnext, hpar]
  · rw [hprev, hnext, hpar, not_not]
  · exact (hab rfl).elim

/-- A path between distinct vertices that `M` leaves unmatched is an augmenting path for `M`
exactly when its edges alternate with respect to `M`. -/
theorem isAugmentingPath_iff_isAlternating {p : G.Walk u v} :
    M.IsAugmentingPath p ↔ p.IsPath ∧ u ≠ v ∧ u ∉ M.verts ∧ v ∉ M.verts ∧
      p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
  refine ⟨fun h ↦ ⟨h.isPath, h.ne, h.start_notMem, h.end_notMem, h.isAlternating⟩,
    fun ⟨hp, huv, hu, hv, halt⟩ ↦ ⟨hp, huv, hu, hv, fun i hi ↦ ?_⟩⟩
  induction i with
  | zero =>
    simp only [Walk.getVert_zero, Nat.not_odd_zero, iff_false]
    exact fun h ↦ hu h.fst_mem
  | succ i ih =>
    -- Consecutive edges meet at an inner vertex, where exactly one of them lies in `M`.
    have h1 := (p.toSubgraph_adj_getVert (i := i) (by omega)).symm
    have h2 := p.toSubgraph_adj_getVert hi
    have hne : p.getVert i ≠ p.getVert (i + 1 + 1) := fun h ↦ by
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) h
      omega
    have := halt.subgraph_adj_iff_not_adj hne h1 h2
    rw [Nat.odd_add_one, ← ih (by omega), M.adj_comm (p.getVert i)]
    tauto

/-- Reversing an augmenting path gives an augmenting path. -/
theorem IsAugmentingPath.reverse {p : G.Walk u v} (hp : M.IsAugmentingPath p) :
    M.IsAugmentingPath p.reverse := by
  rw [isAugmentingPath_iff_isAlternating] at hp ⊢
  obtain ⟨hp, huv, hu, hv, halt⟩ := hp
  exact ⟨hp.reverse, huv.symm, hv, hu, by simpa using halt⟩

/-- An augmenting path is not trivial. -/
theorem IsAugmentingPath.not_nil {p : G.Walk u v} (hp : M.IsAugmentingPath p) : ¬p.Nil :=
  Walk.not_nil_of_ne hp.ne

/-- An augmenting path has odd length. -/
theorem IsAugmentingPath.odd_length {p : G.Walk u v} (hp : M.IsAugmentingPath p) :
    Odd p.length := by
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp.not_nil
  have := hp.adj_getVert_iff (p.length - 1) (by omega)
  rw [Nat.sub_add_cancel hpos, Walk.getVert_length] at this
  have hodd : ¬Odd (p.length - 1) := fun h ↦ hp.end_notMem (this.mpr h).snd_mem
  rw [Nat.odd_sub hpos] at hodd
  simpa using hodd

/-- Exchanging the edges of an augmenting path in and out of a matching gives a matching. -/
theorem IsAugmentingPath.isMatching_symmDiffEdges {p : G.Walk u v} (hM : M.IsMatching)
    (hp : M.IsAugmentingPath p) : (M.symmDiffEdges p.toSubgraph).IsMatching :=
  hM.symmDiffEdges_toSubgraph hp.isPath hp.isAlternating (absurd · hp.start_notMem)
    (absurd · hp.end_notMem)

/-- Exchanging an augmenting path adds its two ends to the vertices of the matching. -/
theorem IsAugmentingPath.verts_symmDiffEdges {p : G.Walk u v} (hM : M.IsMatching)
    (hp : M.IsAugmentingPath p) :
    (M.symmDiffEdges p.toSubgraph).verts = insert u (insert v M.verts) := by
  ext x
  by_cases hxu : x = u
  · subst hxu
    simpa [hM.start_mem_verts_symmDiffEdges_toSubgraph_iff hp.isPath hp.ne] using
      fun h ↦ hp.start_notMem h.fst_mem
  by_cases hxv : x = v
  · subst hxv
    simpa [hM.end_mem_verts_symmDiffEdges_toSubgraph_iff hp.isPath hp.ne, hxu] using
      fun h ↦ hp.end_notMem h.fst_mem
  simp [hM.mem_verts_symmDiffEdges_toSubgraph_iff hp.isPath hp.isAlternating hxu hxv, hxu, hxv]

/-- **Augmentation.** Exchanging the edges of an augmenting path in and out of a matching gives a
matching with one more edge. -/
theorem IsAugmentingPath.encard_edgeSet_symmDiffEdges {p : G.Walk u v} (hM : M.IsMatching)
    (hp : M.IsAugmentingPath p) :
    (M.symmDiffEdges p.toSubgraph).edgeSet.encard = M.edgeSet.encard + 1 := by
  -- Both sides are half the number of vertices of the corresponding matching.
  have h := (hp.isMatching_symmDiffEdges hM).encard_verts
  rw [hp.verts_symmDiffEdges hM, encard_insert_of_notMem (by simp [hp.ne, hp.start_notMem]),
    encard_insert_of_notMem hp.end_notMem, hM.encard_verts] at h
  refine (ENat.mul_right_strictMono two_ne_zero (by simp)).injective ?_
  rw [← h]
  ring

/-- A matching with finitely many edges and an augmenting path is not a maximum matching. -/
theorem IsAugmentingPath.not_isMaximumMatching {p : G.Walk u v} (hp : M.IsAugmentingPath p)
    (hfin : M.edgeSet.Finite) : ¬M.IsMaximumMatching := fun hM ↦ by
  have h := hM.le_encard_edgeSet (hp.isMatching_symmDiffEdges hM.isMatching)
  rw [hp.encard_edgeSet_symmDiffEdges hM.isMatching] at h
  exact h.not_gt ((ENat.lt_add_one_iff hfin.encard_lt_top.ne).mpr le_rfl)

/-! ### Berge's theorem -/

/-- A vertex missed by `M` has exactly one neighbour in the edge symmetric difference of `M` and a
matching `N`: its partner in `N`. -/
theorem IsMatching.symmDiffEdges_adj_iff_of_notMem (hN : N.IsMatching) (hxM : x ∉ M.verts)
    {y : V} (hxy : N.Adj x y) : (M.symmDiffEdges N).Adj x w ↔ w = y := by
  have hMx : ¬M.Adj x w := fun h ↦ hxM h.fst_mem
  simp only [symmDiffEdges_adj, xor_def, hMx, false_and, not_false_eq_true, and_true, false_or]
  exact ⟨fun h ↦ hN.eq_of_adj_left h hxy, by rintro rfl; exact hxy⟩

/-- Let `q` be a path from `z` to `x ≠ z` with edges in the edge symmetric difference of two
matchings `M` and `N`, where `x` is missed by `M` and the path cannot be extended at `z`. Then the
only neighbour of `z` in the edge symmetric difference is the second vertex of `q`. -/
private lemma eq_snd_of_symmDiffEdges_adj (hM : M.IsMatching) (hN : N.IsMatching)
    (hxM : x ∉ M.verts) {y : V} (hxy : N.Adj x y) {z : V} {q : G.Walk z x} (hq : q.IsPath)
    (hqH : ∀ ⦃a b⦄, q.toSubgraph.Adj a b → (M.symmDiffEdges N).Adj a b)
    (hmax : ∀ w, (M.symmDiffEdges N).Adj z w → w ∈ q.support) (hzx : z ≠ x)
    (hzw : (M.symmDiffEdges N).Adj z w) : w = q.snd := by
  have hnil : ¬q.Nil := Walk.not_nil_of_ne hzx
  have hxH (w) := hN.symmDiffEdges_adj_iff_of_notMem (M := M) (w := w) hxM hxy
  by_cases hwx : w = x
  · -- Both `z` and the penultimate vertex of `q` are neighbours of `x`, so they are equal.
    subst hwx
    have hpen := q.toSubgraph_adj_penultimate hnil
    rw [(hxH _).mp (hqH hpen).symm, ← (hxH z).mp hzw.symm] at hpen
    exact (hq.snd_of_toSubgraph_adj hpen).symm
  · -- An inner vertex of `q` already has two neighbours along `q`; `z` must be one of them.
    obtain ⟨a, b, hab, ha, hb⟩ :=
      hq.exists_ne_toSubgraph_adj (hmax w hzw) hzw.ne.symm hwx
    have halt := hM.isAlternating_symmDiffEdges hN
    have hza := halt.eq_or_eq_of_adj hab (by simpa using hqH ha) (by simpa using hqH hb)
      (by simpa using hzw.symm)
    have hqwz : q.toSubgraph.Adj w z := by rcases hza with rfl | rfl <;> assumption
    exact (hq.snd_of_toSubgraph_adj hqwz.symm).symm

/-- If the edge from `z` to `s` lies in `M` but not in the matching `N`, and `s` is the only
neighbour of `z` in the edge symmetric difference of the matching `M` and `N`, then `z` is missed
by `N`. -/
private lemma notMem_verts_of_forall_symmDiffEdges_adj (hM : M.IsMatching) (hN : N.IsMatching)
    {z s : V} (hMz : M.Adj z s) (hNz : ¬N.Adj z s)
    (huniq : ∀ w, (M.symmDiffEdges N).Adj z w → w = s) : z ∉ N.verts := by
  intro hz
  obtain ⟨t, hzt, -⟩ := hN hz
  have hts : t ≠ s := fun h ↦ hNz (h ▸ hzt)
  exact hts (huniq t (symmDiffEdges_adj.mpr
    (xor_def.mpr (.inr ⟨hzt, fun h ↦ hts (hM.eq_of_adj_left h hMz)⟩))))

variable [Finite V]

/-- Let `M` and `N` be matchings of a finite graph and `x` a vertex matched by `N` and missed by
`M`. Either some vertex `z` matched by `N` is joined to `x` by an augmenting path for `M`, and some
matching has the vertices of `N` other than `z` and `x`; or some vertex `z` is matched by `M` and
missed by `N`, and some matching has the vertices of `N` with `x` replaced by `z`. -/
theorem IsMatching.exists_isAugmentingPath_or_exists_isMatching (hM : M.IsMatching)
    (hN : N.IsMatching) (hxN : x ∈ N.verts) (hxM : x ∉ M.verts) :
    (∃ z ∈ N.verts, ∃ p : G.Walk z x, M.IsAugmentingPath p ∧
        ∃ N' : G.Subgraph, N'.IsMatching ∧ N'.verts = N.verts \ {z, x}) ∨
      ∃ z ∈ M.verts, z ∉ N.verts ∧
        ∃ N' : G.Subgraph, N'.IsMatching ∧ N'.verts = insert z (N.verts \ {x}) := by
  set H := M.symmDiffEdges N with hH
  obtain ⟨y, hxy, -⟩ := hN hxN
  have hxH (w) := hN.symmDiffEdges_adj_iff_of_notMem (M := M) (w := w) hxM hxy
  -- A path in `H` ending at `x` that cannot be extended at its start `z`.
  obtain ⟨z, q, hq, hqK, hmax⟩ := exists_isPath_forall_adj_mem_support H x
  have hqH : ∀ ⦃a b⦄, q.toSubgraph.Adj a b → H.Adj a b := fun a b h ↦
    H.mem_edgeSet.mp (hqK _ (Walk.adj_toSubgraph_iff_mem_edges.mp h))
  have hle : q.toSubgraph.spanningCoe ≤ H.spanningCoe := fun _ _ h ↦
    (spanningCoe_adj _ _ _).mpr (hqH ((spanningCoe_adj _ _ _).mp h))
  have hzx : z ≠ x := by
    rintro rfl
    have := hmax y ((hxH y).mpr rfl)
    rw [Walk.nil_iff_support_eq.mp (Walk.isPath_iff_nil.mp hq), List.mem_singleton] at this
    exact hxy.ne this.symm
  have hnil : ¬q.Nil := Walk.not_nil_of_ne hzx
  have huniq (w) := eq_snd_of_symmDiffEdges_adj (w := w) hM hN hxM hxy hq hqH hmax hzx
  have haltq : q.toSubgraph.spanningCoe.IsAlternating N.spanningCoe := by
    refine IsAlternating.mono ?_ hle
    rw [hH, symmDiffEdges_comm]
    exact hN.isAlternating_symmDiffEdges hM
  have hx : N.Adj x q.penultimate := by
    rw [(hxH _).mp (hqH (q.toSubgraph_adj_penultimate hnil)).symm]
    exact hxy
  rcases xor_def.mp (symmDiffEdges_adj.mp (hqH (q.toSubgraph_adj_snd hnil))) with
    ⟨hMz, hNz⟩ | ⟨hNz, hMz⟩
  · -- The path ends at `z` with an edge of `M`: exchange it in `N`.
    have hzN := notMem_verts_of_forall_symmDiffEdges_adj hM hN hMz hNz huniq
    exact .inr ⟨z, hMz.fst_mem, hzN, _, hN.symmDiffEdges_toSubgraph hq haltq (absurd · hzN)
      fun _ ↦ hx, hN.verts_symmDiffEdges_toSubgraph hq hzx haltq hzN hx⟩
  · -- The path ends at `z` with an edge of `N`, so `z` is missed by `M`: the path is augmenting,
    -- and exchanging it in `N` removes both of its ends.
    have hzM := notMem_verts_of_forall_symmDiffEdges_adj hN hM hNz hMz
      fun w hw ↦ huniq w (by rwa [symmDiffEdges_comm])
    exact .inl ⟨z, hNz.fst_mem, q, isAugmentingPath_iff_isAlternating.mpr
      ⟨hq, hzx, hzM, hxM, (hM.isAlternating_symmDiffEdges hN).mono hle⟩, _,
      hN.symmDiffEdges_toSubgraph hq haltq (fun _ ↦ hNz) fun _ ↦ hx,
      hN.verts_symmDiffEdges_toSubgraph_of_adj hq haltq hNz hx⟩

/-- If a matching `N` of a finite graph has more vertices than a matching `M`, then `M` has an
augmenting path. -/
theorem IsMatching.exists_isAugmentingPath_of_ncard_verts_lt (hM : M.IsMatching)
    (hN : N.IsMatching) (h : M.verts.ncard < N.verts.ncard) :
    ∃ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p := by
  induction hn : (N.verts \ M.verts).ncard using Nat.strong_induction_on generalizing N with
  | _ n ih =>
  obtain ⟨x, hxN, hxM⟩ : (N.verts \ M.verts).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h'
    exact (ncard_le_ncard h').not_gt h
  obtain ⟨z, -, p, hp, -⟩ | ⟨z, hzM, hzN, N', hN', hverts⟩ :=
    hM.exists_isAugmentingPath_or_exists_isMatching hN hxN hxM
  · exact ⟨z, x, p, hp⟩
  refine ih _ ?_ hN' ?_ rfl
  · rw [← hn, hverts, insert_sdiff_of_mem _ hzM]
    exact ncard_lt_ncard ((ssubset_iff_of_subset (sdiff_subset_sdiff_left sdiff_subset)).mpr
      ⟨x, ⟨hxN, hxM⟩, fun h ↦ h.1.2 rfl⟩)
  · have := (ncard_pos (toFinite _)).mpr ⟨x, hxN⟩
    have hz : z ∉ N.verts \ {x} := fun h ↦ hzN h.1
    rw [hverts, ncard_insert_of_notMem hz, ncard_sdiff_singleton_of_mem hxN]
    omega

/-- **Berge's theorem.** On a finite vertex type, a matching is a maximum matching if and only if
it has no augmenting path. -/
theorem isMaximumMatching_iff_forall_not_isAugmentingPath (hM : M.IsMatching) :
    M.IsMaximumMatching ↔ ∀ ⦃u v : V⦄ (p : G.Walk u v), ¬M.IsAugmentingPath p := by
  refine ⟨fun hmax _ _ _ hp ↦ hp.not_isMaximumMatching (toFinite _) hmax, fun h ↦ ?_⟩
  refine isMaximumMatching_def.mpr ⟨hM, fun N hN ↦ ?_⟩
  by_contra hlt
  rw [not_le, ← (toFinite M.edgeSet).cast_ncard_eq, ← (toFinite N.edgeSet).cast_ncard_eq,
    Nat.cast_lt] at hlt
  obtain ⟨u, v, p, hp⟩ := hM.exists_isAugmentingPath_of_ncard_verts_lt hN
    (by rw [hM.ncard_verts, hN.ncard_verts]; omega)
  exact h p hp

/-! ### Exchanging edges of maximum matchings -/

/-- In a maximum matching `N` of a finite graph, let `x` be a vertex missed by `N`, adjacent to a
vertex `y` that `N` matches to `z`. Trading the edge `yz` for `xy` gives a maximum matching, whose
vertices are those of `N` with `z` replaced by `x`. -/
theorem IsMaximumMatching.exists_exchange (hN : N.IsMaximumMatching) {x y z : V}
    (hxN : x ∉ N.verts) (hxy : G.Adj x y) (hyz : N.Adj y z) :
    ∃ N' : G.Subgraph, N'.IsMaximumMatching ∧ N'.verts = insert x (N.verts \ {z}) ∧
      N'.edgeSet = N.edgeSet ∆ {s(x, y), s(y, z)} := by
  have hxz : x ≠ z := fun h ↦ hxN (h ▸ hyz.snd_mem)
  have hNx (w : V) : ¬N.Adj x w := fun h ↦ hxN h.fst_mem
  let p : G.Walk x z := .cons hxy (.cons (N.adj_sub hyz) .nil)
  have hp : p.IsPath := by
    simp [p, Walk.cons_isPath_iff, hxy.ne, (N.adj_sub hyz).ne, hxz]
  -- The path `x y z` alternates with respect to `N`: its edge `yz` lies in `N` and `xy` does not.
  have halt : p.toSubgraph.spanningCoe.IsAlternating N.spanningCoe := by
    intro v w w' hww' hw hw'
    simp only [spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges, p, Walk.edges_cons,
      Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hw hw' ⊢
    grind [N.adj_comm]
  have hzy : N.Adj z p.penultimate := by simpa [p] using hyz.symm
  have hN' := hN.isMatching.symmDiffEdges_toSubgraph hp halt (absurd · hxN) fun _ ↦ hzy
  have hverts := hN.isMatching.verts_symmDiffEdges_toSubgraph hp hxz halt hxN hzy
  refine ⟨_, hN'.isMaximumMatching_of_ncard_verts_le hN (toFinite _) ?_, hverts, ?_⟩
  · -- The exchange keeps the number of vertices.
    rw [hverts, ncard_insert_of_notMem (show x ∉ N.verts \ {z} from fun h ↦ hxN h.1),
      ncard_sdiff_singleton_add_one hyz.snd_mem]
  · rw [edgeSet_symmDiffEdges, Walk.edgeSet_toSubgraph]
    congr 1
    ext e
    simp [p, Walk.edgeSet]

/-- Let `M` and `N` be maximum matchings of a finite graph, and `t` a vertex missed by `N`. Some
maximum matching misses `t` and matches every vertex of `M` other than `t`. -/
theorem IsMaximumMatching.exists_sdiff_subset (hM : M.IsMaximumMatching)
    (hN : N.IsMaximumMatching) {t : V} (ht : t ∉ N.verts) :
    ∃ N' : G.Subgraph, N'.IsMaximumMatching ∧ t ∉ N'.verts ∧ M.verts \ {t} ⊆ N'.verts := by
  induction hn : (M.edgeSet \ N.edgeSet).ncard using Nat.strong_induction_on generalizing N with
  | _ n ih =>
  by_cases hsub : M.verts \ {t} ⊆ N.verts
  · exact ⟨N, hN, ht, hsub⟩
  obtain ⟨x, ⟨hxM, hxt⟩, hxN⟩ := not_subset.mp hsub
  obtain ⟨y, hxy, -⟩ := hM.isMatching hxM
  -- The `M`-partner `y` of `x` is matched by `N`, since `N` is a maximal matching.
  have hyN : y ∈ N.verts :=
    ((maximal_isMatching_iff.mp (hN.maximal (toFinite _))).2 (M.adj_sub hxy)).resolve_left hxN
  obtain ⟨z, hyz, -⟩ := hN.isMatching hyN
  obtain ⟨N', hN', hverts, hedges⟩ := hN.exists_exchange hxN (M.adj_sub hxy) hyz
  have htx : t ≠ x := fun h ↦ hxt (h ▸ rfl)
  refine ih _ ?_ hN' (by simp [hverts, ht, htx]) rfl
  -- The exchange adds the edge `xy` of `M` and removes the edge `yz`, which is not in `M`.
  have hxyN : s(x, y) ∉ N.edgeSet := fun h ↦ hxN (Subgraph.mem_edgeSet.mp h).fst_mem
  have hyzM : s(y, z) ∉ M.edgeSet := fun h ↦ hxN <|
    (hM.isMatching.eq_of_adj_left hxy.symm (Subgraph.mem_edgeSet.mp h)) ▸ hyz.snd_mem
  rw [← hn]
  refine ncard_lt_ncard ⟨fun e ⟨heM, heN'⟩ ↦ ⟨heM, fun heN ↦ ?_⟩, fun h ↦ ?_⟩
  · have he : e ∈ ({s(x, y), s(y, z)} : Set (Sym2 V)) := by
      by_contra he
      exact heN' (hedges ▸ mem_symmDiff.mpr (Or.inl ⟨heN, he⟩))
    rcases he with rfl | rfl
    exacts [hxyN heN, hyzM heM]
  · have := (h ⟨Subgraph.mem_edgeSet.mpr hxy, hxyN⟩).2
    rw [hedges, mem_symmDiff] at this
    simp [hxyN] at this

end Subgraph

end SimpleGraph
