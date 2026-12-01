/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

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
`M.symmDiffEdges N` is again a matching.

For the converse half of Berge's theorem, let `M'` be a matching with more vertices than `M`, and
let `x` be a vertex of `M'` missed by `M`. In the edge symmetric difference of `M` and `M'` every
vertex has at most one edge of each matching, so a path in it ending at `x` that cannot be
extended at its other end alternates between the two matchings. Its other end `z` is either
missed by `M`, and the path is augmenting for `M`, or matched by `M` and missed by `M'`. In the
second case exchanging the path in `M'` gives a matching with as many vertices as `M'` that shares
one more vertex with `M`, and an induction on the number of vertices of `M'` missed by `M`
concludes.

## Main definitions

* `SimpleGraph.Subgraph.symmDiffEdges M N`: the subgraph with the edges lying in exactly one of
  `M` and `N`.
* `SimpleGraph.Subgraph.IsAugmentingPath M p`: the walk `p` is an augmenting path for `M`.

## Main results

* `SimpleGraph.Subgraph.IsMatching.symmDiffEdges`: exchanging an alternating subgraph in a
  matching gives a matching.
* `SimpleGraph.Subgraph.isAugmentingPath_iff_isAlternating`: a path between distinct unmatched
  vertices is augmenting exactly when its edges alternate with respect to `M`.
* `SimpleGraph.Subgraph.IsAugmentingPath.verts_symmDiffEdges` and
  `SimpleGraph.Subgraph.IsAugmentingPath.encard_edgeSet_symmDiffEdges`: exchanging an augmenting
  path adds its two ends to the matched vertices and one edge to the matching.
* `SimpleGraph.Subgraph.IsMatching.exists_isAugmentingPath_of_ncard_verts_lt`: on a finite vertex
  type, a matching with fewer vertices than another matching has an augmenting path.
* `SimpleGraph.Subgraph.isMaximumMatching_iff_forall_not_isAugmentingPath`: **Berge's theorem**.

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

/-- A graph that alternates with respect to another graph has at most two neighbours at each
vertex: a third neighbour `c` of `v` equals one of two distinct neighbours `a` and `b`. -/
theorem IsAlternating.eq_or_eq_of_adj {K G' : SimpleGraph V} {v a b c : V}
    (h : K.IsAlternating G') (hab : a ≠ b) (ha : K.Adj v a) (hb : K.Adj v b) (hc : K.Adj v c) :
    c = a ∨ c = b := by
  by_contra! hne
  have := h hab ha hb
  have := h (Ne.symm hne.1) ha hc
  have := h (Ne.symm hne.2) hb hc
  tauto

namespace Subgraph

variable {M N : G.Subgraph} {u v w x : V}

/-! ### The edge symmetric difference -/

/-- The *edge symmetric difference* of two subgraphs `M` and `N` of `G`: its edges are the edges
lying in exactly one of `M` and `N`, and its vertices are the vertices of those edges. Unlike the
spanning subgraph `G.toSubgraph (M.spanningCoe ∆ N.spanningCoe) _`, which Mathlib's proof of
Tutte's theorem exchanges perfect matchings with, it has no isolated vertices, so exchanging an
alternating path in a matching that is not perfect again gives a matching. -/
def symmDiffEdges (M N : G.Subgraph) : G.Subgraph where
  verts := {v | ∃ w, Xor (M.Adj v w) (N.Adj v w)}
  Adj v w := Xor (M.Adj v w) (N.Adj v w)
  adj_sub h := h.elim (fun h ↦ h.1.adj_sub) (fun h ↦ h.1.adj_sub)
  edge_vert h := ⟨_, h⟩
  symm.symm _ _ h := by rwa [M.adj_comm, N.adj_comm]

@[simp]
theorem symmDiffEdges_adj : (M.symmDiffEdges N).Adj v w ↔ Xor (M.Adj v w) (N.Adj v w) :=
  Iff.rfl

@[simp]
theorem mem_verts_symmDiffEdges :
    v ∈ (M.symmDiffEdges N).verts ↔ ∃ w, Xor (M.Adj v w) (N.Adj v w) :=
  Iff.rfl

/-- The edge symmetric difference is commutative. -/
theorem symmDiffEdges_comm (M N : G.Subgraph) : M.symmDiffEdges N = N.symmDiffEdges M := by
  ext <;> simp [xor_comm]

/-- The edges of the edge symmetric difference are the symmetric difference of the edge sets. -/
@[simp]
theorem edgeSet_symmDiffEdges (M N : G.Subgraph) :
    (M.symmDiffEdges N).edgeSet = M.edgeSet ∆ N.edgeSet := by
  ext e
  induction e using Sym2.ind
  simp [Set.mem_symmDiff, Xor]

/-- As a spanning graph, the edge symmetric difference is the symmetric difference of the spanning
graphs. -/
@[simp]
theorem spanningCoe_symmDiffEdges (M N : G.Subgraph) :
    (M.symmDiffEdges N).spanningCoe = M.spanningCoe ∆ N.spanningCoe := by
  ext
  simp

/-- The edge symmetric difference of two matchings alternates with respect to each of them. -/
theorem IsMatching.isAlternating_symmDiffEdges (hM : M.IsMatching) (hN : N.IsMatching) :
    (M.symmDiffEdges N).spanningCoe.IsAlternating M.spanningCoe := by
  intro v w w' hww' hw hw'
  simp only [spanningCoe_adj, symmDiffEdges_adj, Xor] at hw hw' ⊢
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
    have := halt (Ne.symm hne) (by simpa using hNw') (by simpa using hNw'')
    simp only [spanningCoe_adj] at this
    have hMw'' : M.Adj v w'' := by tauto
    exact hNw (hM.eq_of_adj_left hMw'' hMw ▸ hNw'')
  rintro v ⟨w, hw⟩
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  simp only [symmDiffEdges_adj, Xor] at hw hw'
  rcases hw with ⟨hMw, hNw⟩ | ⟨hNw, hMw⟩ <;> rcases hw' with ⟨hMw', hNw'⟩ | ⟨hNw', hMw'⟩
  · exact hM.eq_of_adj_left hMw' hMw
  · exact (hmixed hMw hNw hNw' hMw').elim
  · exact (hmixed hMw' hNw' hNw hMw).elim
  · by_contra hne
    have := halt hne (by simpa using hNw') (by simpa using hNw)
    simp only [spanningCoe_adj] at this
    tauto

/-- A vertex lying on no edge of `N` is a vertex of the edge symmetric difference of a matching `M`
and `N` exactly when it is a vertex of `M`. -/
theorem IsMatching.mem_verts_symmDiffEdges_of_forall_not_adj (hM : M.IsMatching)
    (hv : ∀ w, ¬N.Adj v w) : v ∈ (M.symmDiffEdges N).verts ↔ v ∈ M.verts := by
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
  have := halt hab (by simpa using ha) (by simpa using hb)
  simp only [spanningCoe_adj] at this
  by_cases hMa : M.Adj v a
  · exact ⟨hMa.fst_mem, b, .inr ⟨hb, this.mp hMa⟩⟩
  · exact ⟨(not_not.mp (mt this.mpr hMa)).fst_mem, a, .inr ⟨ha, hMa⟩⟩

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
  have ha' : a ∈ p.toSubgraph.neighborSet (p.getVert i) := ha
  have hb' : b ∈ p.toSubgraph.neighborSet (p.getVert i) := hb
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
    have := halt hne (by simpa using h1) (by simpa using h2)
    simp only [spanningCoe_adj] at this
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

/-- Every vertex of an augmenting path other than its ends is matched by `M`, and stays matched
after exchanging the path. -/
theorem IsAugmentingPath.mem_verts_of_mem_support {p : G.Walk u v} (hp : M.IsAugmentingPath p)
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    x ∈ M.verts ∧ x ∈ (M.symmDiffEdges p.toSubgraph).verts := by
  obtain ⟨a, b, hab, ha, hb⟩ := hp.isPath.exists_ne_toSubgraph_adj hx hxu hxv
  exact mem_verts_and_mem_verts_symmDiffEdges_of_isAlternating
    hp.isAlternating hab ha hb

/-- Exchanging the edges of an augmenting path in and out of a matching gives a matching. -/
theorem IsAugmentingPath.isMatching_symmDiffEdges {p : G.Walk u v} (hM : M.IsMatching)
    (hp : M.IsAugmentingPath p) : (M.symmDiffEdges p.toSubgraph).IsMatching := by
  refine hM.symmDiffEdges hp.isAlternating ?_
  intro x w hxw _ hx
  have hxu : x ≠ u := by rintro rfl; exact hp.start_notMem hx
  have hxv : x ≠ v := by rintro rfl; exact hp.end_notMem hx
  obtain ⟨a, b, hab, ha, hb⟩ :=
    hp.isPath.exists_ne_toSubgraph_adj (p.mem_support_of_adj_toSubgraph hxw) hxu hxv
  by_cases haw : a = w
  · exact ⟨b, fun h ↦ hab (haw.trans h.symm), hb⟩
  · exact ⟨a, haw, ha⟩

/-- Exchanging an augmenting path adds its two ends to the vertices of the matching. -/
theorem IsAugmentingPath.verts_symmDiffEdges {p : G.Walk u v} (hM : M.IsMatching)
    (hp : M.IsAugmentingPath p) :
    (M.symmDiffEdges p.toSubgraph).verts = insert u (insert v M.verts) := by
  ext x
  by_cases hx : x ∈ p.support
  · by_cases hxu : x = u
    · subst hxu
      refine ⟨fun _ ↦ mem_insert _ _, fun _ ↦ ⟨p.snd, .inr ⟨p.toSubgraph_adj_snd hp.not_nil, ?_⟩⟩⟩
      exact fun h ↦ hp.start_notMem h.fst_mem
    by_cases hxv : x = v
    · subst hxv
      refine ⟨fun _ ↦ mem_insert_of_mem _ (mem_insert _ _), fun _ ↦ ⟨p.penultimate,
        .inr ⟨(p.toSubgraph_adj_penultimate hp.not_nil).symm, ?_⟩⟩⟩
      exact fun h ↦ hp.end_notMem h.fst_mem
    have := hp.mem_verts_of_mem_support hx hxu hxv
    simp only [mem_insert_iff, hxu, hxv, false_or]
    exact ⟨fun _ ↦ this.1, fun _ ↦ this.2⟩
  · have hxu : x ≠ u := fun h ↦ hx (h ▸ p.start_mem_support)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ p.end_mem_support)
    simp only [mem_insert_iff, hxu, hxv, false_or]
    exact hM.mem_verts_symmDiffEdges_of_forall_not_adj
      fun w hw ↦ hx (p.mem_support_of_adj_toSubgraph hw)

/-- **Augmentation.** Exchanging the edges of an augmenting path in and out of a matching gives a
matching with one more edge. -/
theorem IsAugmentingPath.encard_edgeSet_symmDiffEdges {p : G.Walk u v} (hM : M.IsMatching)
    (hp : M.IsAugmentingPath p) :
    (M.symmDiffEdges p.toSubgraph).edgeSet.encard = M.edgeSet.encard + 1 := by
  have h := (hp.isMatching_symmDiffEdges hM).encard_verts
  rw [hp.verts_symmDiffEdges hM, encard_insert_of_notMem (by simp [hp.ne, hp.start_notMem]),
    encard_insert_of_notMem hp.end_notMem, hM.encard_verts, add_assoc, one_add_one_eq_two,
    ← mul_add_one] at h
  have h2 : (2 : ℕ∞) ≠ 0 := two_ne_zero
  have h2' : (2 : ℕ∞) ≠ ⊤ := ENat.ofNat_ne_top 2
  exact le_antisymm ((ENat.mul_le_mul_left_iff h2 h2').mp h.symm.le)
    ((ENat.mul_le_mul_left_iff h2 h2').mp h.le)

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
  simp only [symmDiffEdges_adj, Xor, hMx, false_and, not_false_eq_true, and_true, false_or]
  exact ⟨fun h ↦ hN.eq_of_adj_left h hxy, by rintro rfl; exact hxy⟩

/-- A vertex of the walk `q` with two distinct neighbours along `q` has a neighbour along `q`
other than any given vertex. -/
private lemma exists_ne_toSubgraph_adj_of_ne {z : V} {q : G.Walk z x} {a b : V} (hab : a ≠ b)
    (ha : q.toSubgraph.Adj v a) (hb : q.toSubgraph.Adj v b) (w : V) :
    ∃ w', w' ≠ w ∧ q.toSubgraph.Adj v w' := by
  by_cases haw : a = w
  · exact ⟨b, fun h ↦ hab (haw.trans h.symm), hb⟩
  · exact ⟨a, haw, ha⟩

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

/-- Exchanging in a matching `N` a path from `z` to `x` that alternates with respect to `N`, where
`z` is missed by `N` and the edge of the path at `x` lies in `N`, gives a matching on the vertices
of `N` with `x` replaced by `z`. -/
private lemma exchange_of_isAlternating (hN : N.IsMatching) {z : V} {q : G.Walk z x}
    (hq : q.IsPath) (hzx : z ≠ x) (halt : q.toSubgraph.spanningCoe.IsAlternating N.spanningCoe)
    (hzN : z ∉ N.verts) (hx : N.Adj x q.penultimate) :
    (N.symmDiffEdges q.toSubgraph).IsMatching ∧
      (N.symmDiffEdges q.toSubgraph).verts = insert z (N.verts \ {x}) := by
  have hnil : ¬q.Nil := Walk.not_nil_of_ne hzx
  -- The only edge of `q` at `x` is the edge to the penultimate vertex, which lies in `N`.
  have hqx : ∀ ⦃w⦄, q.toSubgraph.Adj x w ↔ w = q.penultimate := fun w ↦
    ⟨fun h ↦ (hq.penultimate_of_toSubgraph_adj h).symm,
      by rintro rfl; exact (q.toSubgraph_adj_penultimate hnil).symm⟩
  refine ⟨hN.symmDiffEdges halt fun v w hvw hNvw hv ↦ ?_, ?_⟩
  · have hvz : v ≠ z := fun h ↦ hzN (h ▸ hv)
    have hvx : v ≠ x := by
      rintro rfl
      exact hNvw ((hqx.mp hvw) ▸ hx)
    obtain ⟨a, b, hab, ha, hb⟩ :=
      hq.exists_ne_toSubgraph_adj (q.mem_support_of_adj_toSubgraph hvw) hvz hvx
    exact exists_ne_toSubgraph_adj_of_ne hab ha hb w
  ext v
  by_cases hv : v ∈ q.support
  · by_cases hvz : v = z
    · subst hvz
      exact ⟨fun _ ↦ mem_insert _ _, fun _ ↦
        ⟨q.snd, .inr ⟨q.toSubgraph_adj_snd hnil, fun h ↦ hzN h.fst_mem⟩⟩⟩
    by_cases hvx : v = x
    · subst hvx
      simp only [mem_insert_iff, hzx.symm, mem_sdiff, mem_singleton_iff, not_true_eq_false,
        and_false, or_self, iff_false]
      rintro ⟨w, ⟨hNw, hqw⟩ | ⟨hqw, hNw⟩⟩
      · exact hqw (hqx.mpr (hN.eq_of_adj_left hNw hx))
      · exact hNw ((hqx.mp hqw) ▸ hx)
    obtain ⟨a, b, hab, ha, hb⟩ := hq.exists_ne_toSubgraph_adj hv hvz hvx
    have := mem_verts_and_mem_verts_symmDiffEdges_of_isAlternating halt hab ha hb
    simp only [mem_insert_iff, hvz, mem_sdiff, mem_singleton_iff, hvx, not_false_eq_true, and_true,
      false_or]
    exact ⟨fun _ ↦ this.1, fun _ ↦ this.2⟩
  · have hvz : v ≠ z := fun h ↦ hv (h ▸ q.start_mem_support)
    have hvx : v ≠ x := fun h ↦ hv (h ▸ q.end_mem_support)
    simp only [mem_insert_iff, hvz, mem_sdiff, mem_singleton_iff, hvx, not_false_eq_true, and_true,
      false_or]
    exact hN.mem_verts_symmDiffEdges_of_forall_not_adj
      fun w hw ↦ hv (q.mem_support_of_adj_toSubgraph hw)

variable [Finite V]

/-- Let `M` and `N` be matchings of a finite graph and `x` a vertex matched by `N` and missed by
`M`. Either `M` has an augmenting path, or some vertex `z` is matched by `M` and missed by `N`, and
some matching has the vertices of `N` with `x` replaced by `z`. -/
private lemma exists_isAugmentingPath_or_exists_isMatching (hM : M.IsMatching)
    (hN : N.IsMatching) (hxN : x ∈ N.verts) (hxM : x ∉ M.verts) :
    (∃ (u v : V) (p : G.Walk u v), M.IsAugmentingPath p) ∨
      ∃ z ∈ M.verts, z ∉ N.verts ∧
        ∃ N' : G.Subgraph, N'.IsMatching ∧ N'.verts = insert z (N.verts \ {x}) := by
  set H := M.symmDiffEdges N with hH
  obtain ⟨y, hxy, -⟩ := hN hxN
  have hxH (w) := hN.symmDiffEdges_adj_iff_of_notMem (M := M) (w := w) hxM hxy
  -- A path in `H` ending at `x` that cannot be extended at its start `z`.
  obtain ⟨z, q, hq, hqK, hmax⟩ := exists_isPath_forall_adj_mem_support H x
  have hqH : ∀ ⦃a b⦄, q.toSubgraph.Adj a b → H.Adj a b := fun a b h ↦
    H.mem_edgeSet.mp (hqK _ (Walk.adj_toSubgraph_iff_mem_edges.mp h))
  have hle : q.toSubgraph.spanningCoe ≤ H.spanningCoe := fun _ _ h ↦ hqH h
  have hzx : z ≠ x := by
    rintro rfl
    have := hmax y ((hxH y).mpr rfl)
    rw [Walk.nil_iff_support_eq.mp (Walk.isPath_iff_nil.mp hq), List.mem_singleton] at this
    exact hxy.ne this.symm
  have hnil : ¬q.Nil := Walk.not_nil_of_ne hzx
  have huniq (w) := eq_snd_of_symmDiffEdges_adj (w := w) hM hN hxM hxy hq hqH hmax hzx
  rcases hqH (q.toSubgraph_adj_snd hnil) with ⟨hMz, hNz⟩ | ⟨hNz, hMz⟩
  · -- The path ends at `z` with an edge of `M`: exchange it in `N`.
    have hzN : z ∉ N.verts := by
      intro hz
      obtain ⟨t, hzt, -⟩ := hN hz
      have hts : t ≠ q.snd := fun h ↦ hNz (h ▸ hzt)
      exact hts (huniq t (.inr ⟨hzt, fun h ↦ hts (hM.eq_of_adj_left h hMz)⟩))
    have haltN : H.spanningCoe.IsAlternating N.spanningCoe := by
      rw [hH, symmDiffEdges_comm]
      exact hN.isAlternating_symmDiffEdges hM
    have hx : N.Adj x q.penultimate := by
      rw [(hxH _).mp (hqH (q.toSubgraph_adj_penultimate hnil)).symm]
      exact hxy
    exact .inr ⟨z, hMz.fst_mem, hzN, _,
      exchange_of_isAlternating hN hq hzx (haltN.mono hle) hzN hx⟩
  · -- The path ends at `z` with an edge of `N`, so `z` is missed by `M`: the path is augmenting.
    have hzM : z ∉ M.verts := by
      intro hz
      obtain ⟨t, hzt, -⟩ := hM hz
      have hts : t ≠ q.snd := fun h ↦ hMz (h ▸ hzt)
      exact hts (huniq t (.inl ⟨hzt, fun h ↦ hts (hN.eq_of_adj_left h hNz)⟩))
    exact .inl ⟨z, x, q, isAugmentingPath_iff_isAlternating.mpr
      ⟨hq, hzx, hzM, hxM, (hM.isAlternating_symmDiffEdges hN).mono hle⟩⟩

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
  obtain h' | ⟨z, hzM, hzN, N', hN', hverts⟩ :=
    exists_isAugmentingPath_or_exists_isMatching hM hN hxN hxM
  · exact h'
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

end Subgraph

end SimpleGraph
