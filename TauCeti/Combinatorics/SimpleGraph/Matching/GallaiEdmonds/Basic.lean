/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import TauCeti.Combinatorics.SimpleGraph.Matching.Berge
import TauCeti.Data.Set.Card

/-!
# The Gallai–Edmonds sets and deleting a vertex of `A(G)`

The Gallai–Edmonds structure theorem describes the maximum matchings of a finite graph `G` through
a partition of its vertices into three sets:

* `D(G)`, the vertices missed by some maximum matching;
* `A(G)`, the vertices outside `D(G)` with a neighbour in `D(G)`;
* `C(G)`, the remaining vertices.

Every maximum matching covers `A(G)` and `C(G)`, and no vertex of `C(G)` is adjacent to a vertex of
`D(G)`. This file defines the three sets, proves these facts, and proves the *stability lemma*
that the decomposition is built on: deleting a vertex `a ∈ A(G)` lowers the matching number by
exactly one and leaves the three sets unchanged apart from removing `a` from `A(G)`. Deleting the
vertices of `A(G)` one at a time thus separates `D(G)` from `C(G)` without changing them; this is
the route to showing that the components of the subgraph on `D(G)` are factor-critical and that
the subgraph on `C(G)` has a perfect matching.

The graph `G − a` is represented by Mathlib's `G.deleteIncidenceSet a`, which keeps the vertex `a`
but deletes its edges. The isolated vertex `a` is missed by every matching, so it lies in the set
`D` of `G.deleteIncidenceSet a`; apart from it, the sets are those of the graph with `a` deleted.

## Main definitions

* `SimpleGraph.gallaiEdmondsD G`, `SimpleGraph.gallaiEdmondsA G`, `SimpleGraph.gallaiEdmondsC G`:
  the sets `D(G)`, `A(G)` and `C(G)`.

## Main results

* `SimpleGraph.Subgraph.IsMaximumMatching.mem_verts_of_notMem_gallaiEdmondsD`: every maximum
  matching covers each vertex outside `D(G)`.
* `SimpleGraph.not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD`: no vertex of `C(G)` is
  adjacent to a vertex of `D(G)`.
* `SimpleGraph.mem_gallaiEdmondsD_of_adj`, `SimpleGraph.mem_gallaiEdmondsC_of_adj`: an edge
  leaving `D(G)` or `C(G)` ends in `A(G)`.
* `SimpleGraph.gallaiEdmondsD_eq_empty_iff`: on a finite vertex type, `D(G)` is empty if and only if
  `G` has a perfect matching.
* `SimpleGraph.gallaiEdmondsD_eq_univ_of_matchingNum_eq_top`: if `ν(G) = ⊤`, then `D(G)` is the
  whole vertex set.
* `SimpleGraph.mem_gallaiEdmondsD_of_injective`: an indexed family of `ν(G)` pairwise disjoint edges
  avoiding `v` shows that `v` lies in `D(G)`.
* `SimpleGraph.IsVertexCover.disjoint_gallaiEdmondsD`,
  `SimpleGraph.IsVertexCover.gallaiEdmondsA_eq`: a finite vertex cover `c` with at most `ν(G)`
  vertices is disjoint from `D(G)`, and if `D(G)` is the whole complement of `c`, then `A(G) = c`
  and `C(G)` is empty.
* `SimpleGraph.gallaiEdmondsD_sum`, `SimpleGraph.gallaiEdmondsA_sum`,
  `SimpleGraph.gallaiEdmondsC_sum`: for graphs with finite matching numbers, the sets of a disjoint
  sum `G ⊕g H` are the unions of the sets of `G` and `H`.
* `SimpleGraph.matchingNum_deleteIncidenceSet_add_one`,
  `SimpleGraph.gallaiEdmondsD_deleteIncidenceSet`, `SimpleGraph.gallaiEdmondsA_deleteIncidenceSet`
  and `SimpleGraph.gallaiEdmondsC_deleteIncidenceSet`: **the stability lemma**. On a finite vertex
  type, for `a ∈ A(G)`, `ν(G − a) + 1 = ν(G)`, and `G − a` has the sets `D(G) ∪ {a}`,
  `A(G) \ {a}` and `C(G)`.

* `SimpleGraph.gallaiEdmondsA_induction_on`: induction on finite graphs by isolating vertices of
  `A(G)` until it is empty.

## Implementation notes

The inclusion `D(G − a) ⊆ D(G) ∪ {a}` is the heart of the stability lemma. Let `N` be a matching
with `ν(G) − 1` edges that misses `a` and a vertex `u ≠ a`; we find a maximum matching of `G` that
misses `u`. Choose a neighbour `d ∈ D(G)` of `a` and a maximum matching `M` missing `d`; we may
assume that `M` covers `u`. Following the edges of the symmetric difference of `M` and `N` from `u`
(`SimpleGraph.Subgraph.IsMatching.exists_isAugmentingPath_or_exists_isMatching`) either exchanges
`u` in `M` for a vertex `M` misses, or gives an augmenting path for `N` from a vertex `z` to `u`
whose exchange in `M` removes `z` and `u`. In the second case `z = a`, since otherwise exchanging
the path in `N` would give a maximum matching missing `a`, and adding the edge `ad` to the
exchanged `M` gives a maximum matching missing `u`.

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 9
  (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. 17 (1965), 449–467.
* M. X. Goemans, *Advanced Combinatorial Optimization*, MIT course 18.438, Lecture 3 (2009),
  Theorem 2, p. 3-2.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a v w : V}

/-! ### The sets `D(G)`, `A(G)` and `C(G)` -/

/-- The set `D(G)` of the Gallai–Edmonds decomposition: the vertices missed by some maximum
matching of `G`. -/
def gallaiEdmondsD (G : SimpleGraph V) : Set V :=
  {v | ∃ M : G.Subgraph, M.IsMaximumMatching ∧ v ∉ M.verts}

/-- The set `A(G)` of the Gallai–Edmonds decomposition: the vertices outside `D(G)` with a
neighbour in `D(G)`. -/
def gallaiEdmondsA (G : SimpleGraph V) : Set V :=
  {v | v ∉ G.gallaiEdmondsD ∧ ∃ w ∈ G.gallaiEdmondsD, G.Adj v w}

/-- The set `C(G)` of the Gallai–Edmonds decomposition: the vertices in neither `D(G)` nor
`A(G)`. -/
def gallaiEdmondsC (G : SimpleGraph V) : Set V :=
  {v | v ∉ G.gallaiEdmondsD ∧ v ∉ G.gallaiEdmondsA}

theorem mem_gallaiEdmondsD_iff :
    v ∈ G.gallaiEdmondsD ↔ ∃ M : G.Subgraph, M.IsMaximumMatching ∧ v ∉ M.verts :=
  Iff.rfl

/-- A vertex lies outside `D(G)` exactly when every maximum matching covers it. -/
theorem notMem_gallaiEdmondsD_iff :
    v ∉ G.gallaiEdmondsD ↔ ∀ M : G.Subgraph, M.IsMaximumMatching → v ∈ M.verts := by
  simp [mem_gallaiEdmondsD_iff]

@[simp]
theorem mem_gallaiEdmondsA_iff :
    v ∈ G.gallaiEdmondsA ↔ v ∉ G.gallaiEdmondsD ∧ ∃ w ∈ G.gallaiEdmondsD, G.Adj v w :=
  Iff.rfl

@[simp]
theorem mem_gallaiEdmondsC_iff :
    v ∈ G.gallaiEdmondsC ↔ v ∉ G.gallaiEdmondsD ∧ v ∉ G.gallaiEdmondsA :=
  Iff.rfl

/-- Every maximum matching covers each vertex outside `D(G)`. -/
theorem Subgraph.IsMaximumMatching.mem_verts_of_notMem_gallaiEdmondsD {M : G.Subgraph}
    (hM : M.IsMaximumMatching) (hv : v ∉ G.gallaiEdmondsD) : v ∈ M.verts :=
  notMem_gallaiEdmondsD_iff.mp hv M hM

theorem disjoint_gallaiEdmondsD_gallaiEdmondsA : Disjoint G.gallaiEdmondsD G.gallaiEdmondsA :=
  Set.disjoint_left.mpr fun _ hD hA ↦ (mem_gallaiEdmondsA_iff.mp hA).1 hD

theorem disjoint_gallaiEdmondsD_gallaiEdmondsC : Disjoint G.gallaiEdmondsD G.gallaiEdmondsC :=
  Set.disjoint_left.mpr fun _ hD hC ↦ (mem_gallaiEdmondsC_iff.mp hC).1 hD

theorem disjoint_gallaiEdmondsA_gallaiEdmondsC : Disjoint G.gallaiEdmondsA G.gallaiEdmondsC :=
  Set.disjoint_left.mpr fun _ hA hC ↦ (mem_gallaiEdmondsC_iff.mp hC).2 hA

/-- `C(G)` is the complement of `D(G) ∪ A(G)`. -/
theorem gallaiEdmondsC_eq_compl : G.gallaiEdmondsC = (G.gallaiEdmondsD ∪ G.gallaiEdmondsA)ᶜ := by
  ext v
  simp only [mem_gallaiEdmondsC_iff, mem_compl_iff, mem_union, not_or]

/-- The sets `D(G)`, `A(G)` and `C(G)` cover every vertex. -/
theorem gallaiEdmondsD_union_gallaiEdmondsA_union_gallaiEdmondsC :
    G.gallaiEdmondsD ∪ G.gallaiEdmondsA ∪ G.gallaiEdmondsC = univ := by
  rw [gallaiEdmondsC_eq_compl, union_compl_self]

/-- No vertex of `C(G)` is adjacent to a vertex of `D(G)`. -/
theorem not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD (hv : v ∈ G.gallaiEdmondsC)
    (hw : w ∈ G.gallaiEdmondsD) : ¬G.Adj v w :=
  fun hvw ↦ hv.2 ⟨hv.1, w, hw, hvw⟩

/-- A neighbour outside `A(G)` of a vertex of `D(G)` lies in `D(G)`. -/
theorem mem_gallaiEdmondsD_of_adj (hv : v ∈ G.gallaiEdmondsD) (hvw : G.Adj v w)
    (hw : w ∉ G.gallaiEdmondsA) : w ∈ G.gallaiEdmondsD := by
  by_contra hwD
  exact hw ⟨hwD, v, hv, hvw.symm⟩

/-- A neighbour outside `A(G)` of a vertex of `C(G)` lies in `C(G)`. -/
theorem mem_gallaiEdmondsC_of_adj (hv : v ∈ G.gallaiEdmondsC) (hvw : G.Adj v w)
    (hw : w ∉ G.gallaiEdmondsA) : w ∈ G.gallaiEdmondsC :=
  ⟨fun hwD ↦ not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD hv hwD hvw, hw⟩

/-- In the edgeless graph every vertex lies in `D`: its only maximum matching is empty. -/
@[simp]
theorem gallaiEdmondsD_bot : (⊥ : SimpleGraph V).gallaiEdmondsD = univ :=
  eq_univ_of_forall fun _ ↦ ⟨⊥, Subgraph.isMaximumMatching_of_bot_iff.mpr rfl, by simp⟩

/-- On a finite vertex type, `D(G)` is empty if and only if `G` has a perfect matching. -/
theorem gallaiEdmondsD_eq_empty_iff [Finite V] :
    G.gallaiEdmondsD = ∅ ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  refine ⟨fun h ↦ ?_, fun ⟨M, hM⟩ ↦ eq_empty_of_forall_notMem fun v ⟨N, hN, hvN⟩ ↦ hvN ?_⟩
  · obtain ⟨M, hM⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
    refine ⟨M, hM.isMatching, fun v ↦ hM.mem_verts_of_notMem_gallaiEdmondsD (by simp [h])⟩
  · -- A maximum matching has as many vertices as the perfect matching `M`, so all of them.
    have h := hN.ncard_verts_eq hM.isMaximumMatching
    rw [hM.2.verts_eq_univ] at h
    rw [eq_of_subset_of_ncard_le (subset_univ _) h.ge]
    exact mem_univ v

/-- If the matching number is infinite, then every vertex is missed by some maximum matching, since
an infinite matching stays infinite when one edge is deleted. -/
theorem gallaiEdmondsD_eq_univ_of_matchingNum_eq_top (h : G.matchingNum = ⊤) :
    G.gallaiEdmondsD = univ := by
  obtain ⟨M, hmax⟩ := G.exists_maximal_isMatching
  obtain ⟨hM, hcov⟩ := Subgraph.maximal_isMatching_iff.mp hmax
  have hinf : M.verts.Infinite := encard_eq_top_iff.mp <| top_unique <|
    (matchingNum_eq_top_iff_vertexCoverNum_eq_top.mp h).symm.le.trans hcov.vertexCoverNum_le
  have hmem {N : G.Subgraph} (hN : N.IsMatching) (hNinf : N.verts.Infinite) {v : V}
      (hv : v ∉ N.verts) : v ∈ G.gallaiEdmondsD := by
    refine ⟨N, Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr ⟨hN, ?_⟩, hv⟩
    rw [h, encard_eq_top_iff]
    exact hN.finite_edgeSet_iff.not.mpr hNinf
  refine eq_univ_of_forall fun v ↦ ?_
  by_cases hv : v ∈ M.verts
  · obtain ⟨w, hvw, -⟩ := hM hv
    refine hmem (hM.deleteVerts_of_adj hvw) ?_ (by simp)
    rw [Subgraph.deleteVerts_verts]
    exact hinf.sdiff (toFinite {v, w})
  · exact hmem hM hinf hv

/-- If every vertex is covered by all maximum matchings, then `A(G)` is empty. -/
theorem gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_empty (h : G.gallaiEdmondsD = ∅) :
    G.gallaiEdmondsA = ∅ := by
  ext v
  simp [h]

/-- If every vertex is missed by some maximum matching, then `A(G)` is empty. -/
theorem gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_univ (h : G.gallaiEdmondsD = univ) :
    G.gallaiEdmondsA = ∅ := by
  ext v
  simp [h]

/-- If every vertex is missed by some maximum matching, then `C(G)` is empty. -/
theorem gallaiEdmondsC_eq_empty_of_gallaiEdmondsD_eq_univ (h : G.gallaiEdmondsD = univ) :
    G.gallaiEdmondsC = ∅ := by
  ext v
  simp [h]

/-- `C(G)` is the whole vertex set if and only if every maximum matching covers every vertex. On a
finite vertex type this means that `G` has a perfect matching
(`SimpleGraph.gallaiEdmondsD_eq_empty_iff`). -/
theorem gallaiEdmondsC_eq_univ_iff : G.gallaiEdmondsC = univ ↔ G.gallaiEdmondsD = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using disjoint_gallaiEdmondsD_gallaiEdmondsC (G := G)
  · rw [gallaiEdmondsC_eq_compl, h, gallaiEdmondsA_eq_empty_of_gallaiEdmondsD_eq_empty h,
      union_empty, compl_empty]

/-! ### Certificates for the sets -/

/-- A vertex `v` lies in `D(G)` if some family of pairwise disjoint edges `s(a i, b i)` avoids `v`
and has at least as many members as the matching number. -/
theorem mem_gallaiEdmondsD_of_injective {ι : Type*} {x y : ι → V}
    (hxy : Function.Injective (Sum.elim x y)) (hadj : ∀ i, G.Adj (x i) (y i))
    (hcard : G.matchingNum ≤ ENat.card ι) (hx : ∀ i, x i ≠ v) (hy : ∀ i, y i ≠ v) :
    v ∈ G.gallaiEdmondsD := by
  obtain ⟨M, hM, hMv, hMe⟩ := exists_isMatching_verts_eq_range_union_range hxy hadj
  refine ⟨M, Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr
    ⟨hM, le_antisymm hM.encard_edgeSet_le_matchingNum (hMe ▸ hcard)⟩, ?_⟩
  simp [hMv, hx, hy]

section VertexCover

variable {c : Set V}

/-- Every maximum matching covers a finite vertex cover `c` with at most `ν(G)` vertices, so `c` is
disjoint from `D(G)`. -/
theorem IsVertexCover.disjoint_gallaiEdmondsD (hc : G.IsVertexCover c) (hfin : c.Finite)
    (h : c.encard ≤ G.matchingNum) : Disjoint c G.gallaiEdmondsD := by
  refine Set.disjoint_left.mpr fun v hv ⟨M, hM, hvM⟩ ↦ ?_
  -- If `M` misses `v`, it is a matching of `G − v`, which `c \ {v}` covers.
  obtain ⟨N, hN, -, hNe⟩ := hM.isMatching.exists_isMatching_deleteIncidenceSet hvM
  have hc' : (G.deleteIncidenceSet v).IsVertexCover (c \ {v}) := fun x y hxy ↦ by
    obtain ⟨hxy, hxv, hyv⟩ := deleteIncidenceSet_adj.mp hxy
    exact (hc hxy).imp (⟨·, hxv⟩) (⟨·, hyv⟩)
  have hle := hN.encard_edgeSet_le_encard_of_isVertexCover hc'
  rw [hNe, hM.encard_edgeSet_eq] at hle
  exact (hfin.sdiff.encard_lt_encard (sdiff_singleton_ssubset.mpr hv)).not_ge (h.trans hle)

/-- If `c` is a finite vertex cover with at most `ν(G)` vertices and every vertex outside `c` lies
in `D(G)`, then `D(G)` is the complement of `c`. -/
theorem IsVertexCover.gallaiEdmondsD_eq_compl (hc : G.IsVertexCover c) (hfin : c.Finite)
    (h : c.encard ≤ G.matchingNum) (hD : cᶜ ⊆ G.gallaiEdmondsD) : G.gallaiEdmondsD = cᶜ :=
  (subset_compl_iff_disjoint_left.mpr (hc.disjoint_gallaiEdmondsD hfin h)).antisymm hD

/-- If `c` is a finite vertex cover with at most `ν(G)` vertices and every vertex outside `c` lies
in `D(G)`, then `A(G) = c`. -/
theorem IsVertexCover.gallaiEdmondsA_eq (hc : G.IsVertexCover c) (hfin : c.Finite)
    (h : c.encard ≤ G.matchingNum) (hD : cᶜ ⊆ G.gallaiEdmondsD) : G.gallaiEdmondsA = c := by
  ext v
  rw [mem_gallaiEdmondsA_iff, hc.gallaiEdmondsD_eq_compl hfin h hD, mem_compl_iff, not_not,
    and_iff_left_iff_imp]
  intro hv
  -- As `c` is a minimum vertex cover, `c \ {v}` misses an edge, whose other end is outside `c`.
  by_contra! hvc
  have hc' : G.IsVertexCover (c \ {v}) := fun x y hxy ↦ by
    by_cases hxv : x = v
    · subst hxv
      exact .inr ⟨not_not.mp fun hy ↦ hvc y hy hxy, hxy.ne'⟩
    by_cases hyv : y = v
    · subst hyv
      exact .inl ⟨not_not.mp fun hx ↦ hvc x hx hxy.symm, hxv⟩
    exact (hc hxy).imp (⟨·, hxv⟩) (⟨·, hyv⟩)
  exact (hfin.sdiff.encard_lt_encard (sdiff_singleton_ssubset.mpr hv)).not_ge
    ((h.trans G.matchingNum_le_vertexCoverNum).trans hc'.vertexCoverNum_le)

/-- If `c` is a vertex cover with at most `ν(G)` vertices and every vertex outside `c` lies in
`D(G)`, then `C(G)` is empty. -/
theorem IsVertexCover.gallaiEdmondsC_eq_empty (hc : G.IsVertexCover c)
    (h : c.encard ≤ G.matchingNum) (hD : cᶜ ⊆ G.gallaiEdmondsD) : G.gallaiEdmondsC = ∅ := by
  by_cases hfin : c.Finite
  · rw [gallaiEdmondsC_eq_compl, hc.gallaiEdmondsD_eq_compl hfin h hD,
      hc.gallaiEdmondsA_eq hfin h hD, compl_union_self, compl_univ]
  · exact gallaiEdmondsC_eq_empty_of_gallaiEdmondsD_eq_univ <|
      gallaiEdmondsD_eq_univ_of_matchingNum_eq_top <|
      top_unique ((encard_eq_top_iff.mpr hfin).symm.le.trans h)

end VertexCover

/-! ### Disjoint sums -/

section Sum

variable {W : Type*} {H : SimpleGraph W}

/-- For graphs with finite matching numbers, `D(G ⊕g H)` is the disjoint union of `D(G)` and
`D(H)`. -/
@[simp]
theorem gallaiEdmondsD_sum (hG : G.matchingNum ≠ ⊤) (hH : H.matchingNum ≠ ⊤) :
    (G ⊕g H).gallaiEdmondsD = Sum.inl '' G.gallaiEdmondsD ∪ Sum.inr '' H.gallaiEdmondsD := by
  obtain ⟨A₀, hA₀⟩ := G.exists_isMaximumMatching hG
  obtain ⟨B₀, hB₀⟩ := H.exists_isMaximumMatching hH
  ext x
  simp only [mem_gallaiEdmondsD_iff, (G.subgraphSumEquiv H).symm.surjective.exists, Prod.exists,
    isMaximumMatching_subgraphSumEquiv_symm_iff hG hH]
  cases x with
  | inl v =>
    simpa using ⟨fun ⟨A, ⟨hA, _⟩, hv⟩ ↦ ⟨A, hA, hv⟩, fun ⟨A, hA, hv⟩ ↦ ⟨A, ⟨hA, B₀, hB₀⟩, hv⟩⟩
  | inr w =>
    simpa using ⟨fun ⟨_, B, ⟨_, hB⟩, hw⟩ ↦ ⟨B, hB, hw⟩, fun ⟨B, hB, hw⟩ ↦ ⟨A₀, B, ⟨hA₀, hB⟩, hw⟩⟩

/-- For graphs with finite matching numbers, `A(G ⊕g H)` is the disjoint union of `A(G)` and
`A(H)`. -/
@[simp]
theorem gallaiEdmondsA_sum (hG : G.matchingNum ≠ ⊤) (hH : H.matchingNum ≠ ⊤) :
    (G ⊕g H).gallaiEdmondsA = Sum.inl '' G.gallaiEdmondsA ∪ Sum.inr '' H.gallaiEdmondsA := by
  ext (v | w) <;> simp [hG, hH]

/-- For graphs with finite matching numbers, `C(G ⊕g H)` is the disjoint union of `C(G)` and
`C(H)`. -/
@[simp]
theorem gallaiEdmondsC_sum (hG : G.matchingNum ≠ ⊤) (hH : H.matchingNum ≠ ⊤) :
    (G ⊕g H).gallaiEdmondsC = Sum.inl '' G.gallaiEdmondsC ∪ Sum.inr '' H.gallaiEdmondsC := by
  ext (v | w) <;> simp [hG, hH]

end Sum

/-! ### The stability lemma -/

section Stability

variable {M N : G.Subgraph}

variable [Finite V]

/-- For `a ∈ A(G)`, deleting the edge at `a` from a maximum matching `M` gives a matching of
`G − a` that lies inside `M` and has one edge fewer than the matching number of `G`. -/
private lemma exists_isMatching_of_mem_gallaiEdmondsA (ha : a ∈ G.gallaiEdmondsA)
    (hM : M.IsMaximumMatching) :
    ∃ N : (G.deleteIncidenceSet a).Subgraph, N.IsMatching ∧ N.verts ⊆ M.verts ∧
      N.edgeSet.encard + 1 = G.matchingNum := by
  have haM := hM.mem_verts_of_notMem_gallaiEdmondsD ha.1
  obtain ⟨b, hab, -⟩ := hM.isMatching haM
  have hK := hM.isMatching.deleteVerts_of_adj hab
  obtain ⟨N, hN, hNv, hNe⟩ := hK.exists_isMatching_deleteIncidenceSet (a := a) fun h ↦ h.2 (by simp)
  refine ⟨N, hN, hNv ▸ fun _ h ↦ h.1,
    hNe ▸ (hK.encard_edgeSet_add_one_eq_matchingNum_iff hM).mpr ?_⟩
  rw [Subgraph.deleteVerts_verts]
  exact ncard_sdiff_pair_add_two hab.ne haM hab.snd_mem

/-- Let `M` be a maximum matching that covers `a` and `u ≠ a` and misses a neighbour `d` of `a`. If
some matching has the vertices of `M` other than `a` and `u`, then adding the edge `ad` to it gives
a maximum matching missing `u`. -/
private lemma mem_gallaiEdmondsD_of_isMatching_verts_eq {M' : G.Subgraph} (hM : M.IsMaximumMatching)
    {d u : V} (had : G.Adj a d) (hdM : d ∉ M.verts) (haM : a ∈ M.verts) (huM : u ∈ M.verts)
    (hau : a ≠ u) (hM' : M'.IsMatching) (hM'v : M'.verts = M.verts \ {a, u}) :
    u ∈ G.gallaiEdmondsD := by
  have hdu : d ≠ u := fun h ↦ hdM (h ▸ huM)
  have hdisj : Disjoint M'.verts {a, d} := by
    rw [hM'v, disjoint_iff_forall_ne]
    rintro x ⟨hxM, hxau⟩ y (rfl | rfl) rfl
    · exact hxau (mem_insert _ _)
    · exact hdM hxM
  refine ⟨M' ⊔ G.subgraphOfAdj had, ?_, by simp [hM'v, hau.symm, hdu.symm]⟩
  refine (hM'.sup_subgraphOfAdj had fun x hx hx' ↦ Set.disjoint_left.mp hdisj hx
    hx').isMaximumMatching_of_ncard_verts_le hM (toFinite _) ?_
  rw [Subgraph.verts_sup, subgraphOfAdj_verts, ncard_union_eq hdisj, hM'v, ncard_pair had.ne,
    ncard_sdiff_pair_add_two hau haM huM]

/-- For `a ∈ A(G)`, a matching with one edge fewer than the matching number that misses `a` misses
no vertex other than `a` outside `D(G)`. -/
private lemma mem_gallaiEdmondsD_of_isMatching (ha : a ∈ G.gallaiEdmondsA) (hN : N.IsMatching)
    (haN : a ∉ N.verts) (hcard : N.edgeSet.encard + 1 = G.matchingNum) {u : V}
    (huN : u ∉ N.verts) (hua : u ≠ a) : u ∈ G.gallaiEdmondsD := by
  obtain ⟨haD, d, ⟨M, hM, hdM⟩, had⟩ := ha
  by_cases huM : u ∉ M.verts
  · exact ⟨M, hM, huM⟩
  rw [not_not] at huM
  have hfin : M.edgeSet.Finite := toFinite _
  have hNM := (hN.encard_edgeSet_add_one_eq_matchingNum_iff hM).mp hcard
  rcases hN.exists_isAugmentingPath_or_exists_isMatching hM.isMatching huM huN with
    ⟨z, hzM, p, hp, M', hM', hM'v⟩ | ⟨z, hzN, hzM, M', hM', hM'v⟩
  · by_cases hza : z = a
    · -- Exchanging the path in `M` misses `a` and `u`; adding the edge `ad` covers `a` again.
      subst hza
      exact mem_gallaiEdmondsD_of_isMatching_verts_eq hM had hdM hzM huM hp.ne hM' hM'v
    · -- Exchanging the path in `N` would give a maximum matching missing `a`.
      refine absurd ⟨N.symmDiffEdges p.toSubgraph, ?_, ?_⟩ haD
      · refine (hp.isMatching_symmDiffEdges hN).isMaximumMatching_of_ncard_verts_le hM hfin ?_
        rw [hp.verts_symmDiffEdges hN, ncard_insert_of_notMem (by simp [hp.ne, hp.start_notMem]),
          ncard_insert_of_notMem huN]
        omega
      · simp [hp.verts_symmDiffEdges hN, Ne.symm hza, hua.symm, haN]
  · -- Exchanging `u` in `M` for a vertex `z` missed by `M` gives a maximum matching missing `u`.
    have hzu : z ≠ u := fun h ↦ huN (h ▸ hzN)
    refine ⟨M', hM'.isMaximumMatching_of_ncard_verts_le hM hfin ?_, by simp [hM'v, hzu.symm]⟩
    rw [hM'v, ncard_insert_of_notMem fun h ↦ hzM (mem_of_mem_sdiff h),
      ncard_sdiff_singleton_of_mem huM]
    have := (ncard_pos (toFinite M.verts)).mpr ⟨u, huM⟩
    omega

/-- **The stability lemma**, matching number: on a finite vertex type, deleting a vertex
`a ∈ A(G)` lowers the matching number by exactly one. -/
theorem matchingNum_deleteIncidenceSet_add_one (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).matchingNum + 1 = G.matchingNum := by
  obtain ⟨M, hM⟩ := G.exists_isMaximumMatching matchingNum_ne_top_of_finite
  obtain ⟨N, hN⟩ := (G.deleteIncidenceSet a).exists_isMaximumMatching matchingNum_ne_top_of_finite
  obtain ⟨N', hN', haN', -, hN'e⟩ := hN.isMatching.exists_isMatching_of_deleteIncidenceSet
  obtain ⟨K, hK, -, hKe⟩ := exists_isMatching_of_mem_gallaiEdmondsA ha hM
  refine le_antisymm ?_ ?_
  · -- A matching of `G` with `ν(G)` edges that misses `a` would put `a` in `D(G)`.
    rw [← hN.encard_edgeSet_eq, ← hN'e]
    refine Order.add_one_le_of_lt (hN'.encard_edgeSet_le_matchingNum.lt_of_ne fun h ↦ ha.1
      ⟨N', Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr ⟨hN', h⟩, haN'⟩)
  · rw [← hKe]
    gcongr
    exact hK.encard_edgeSet_le_matchingNum

/-- **The stability lemma**, the set `D`: on a finite vertex type, for `a ∈ A(G)`, the vertices
missed by some maximum matching of `G − a` are those of `D(G)` and the isolated vertex `a`. -/
theorem gallaiEdmondsD_deleteIncidenceSet (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).gallaiEdmondsD = insert a G.gallaiEdmondsD := by
  have hν := matchingNum_deleteIncidenceSet_add_one ha
  ext v
  refine ⟨fun ⟨N, hN, hvN⟩ ↦ ?_, ?_⟩
  · by_cases hva : v = a
    · exact .inl hva
    obtain ⟨N', hN', haN', hN'v, hN'e⟩ := hN.isMatching.exists_isMatching_of_deleteIncidenceSet
    refine .inr (mem_gallaiEdmondsD_of_isMatching ha hN' haN' ?_ (hN'v ▸ hvN) hva)
    rw [hN'e, hN.encard_edgeSet_eq, hν]
  · rintro (rfl | ⟨M, hM, hvM⟩)
    · obtain ⟨N, hN⟩ := (G.deleteIncidenceSet v).exists_isMaximumMatching
        matchingNum_ne_top_of_finite
      exact ⟨N, hN, hN.isMatching.notMem_verts_deleteIncidenceSet⟩
    · obtain ⟨K, hK, hKM, hKe⟩ := exists_isMatching_of_mem_gallaiEdmondsA ha hM
      exact ⟨K, Subgraph.isMaximumMatching_iff_encard_edgeSet_eq.mpr
        ⟨hK, WithTop.add_right_cancel ENat.one_ne_top (hKe.trans hν.symm)⟩, fun h ↦ hvM (hKM h)⟩

/-- **The stability lemma**, the set `A`: on a finite vertex type, for `a ∈ A(G)`, the set `A` of
`G − a` is `A(G) \ {a}`. -/
theorem gallaiEdmondsA_deleteIncidenceSet (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).gallaiEdmondsA = G.gallaiEdmondsA \ {a} := by
  ext v
  simp only [mem_gallaiEdmondsA_iff, gallaiEdmondsD_deleteIncidenceSet ha, mem_insert_iff,
    deleteIncidenceSet_adj, mem_sdiff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨hva, hvD⟩, w, hw, hvw, -, hwa⟩
    exact ⟨⟨hvD, w, hw.resolve_left hwa, hvw⟩, hva⟩
  · rintro ⟨⟨hvD, w, hw, hvw⟩, hva⟩
    exact ⟨⟨hva, hvD⟩, w, .inr hw, hvw, hva, fun h ↦ ha.1 (h ▸ hw)⟩

/-- **The stability lemma**, the set `C`: on a finite vertex type, for `a ∈ A(G)`, the set `C` of
`G − a` is `C(G)`. -/
theorem gallaiEdmondsC_deleteIncidenceSet (ha : a ∈ G.gallaiEdmondsA) :
    (G.deleteIncidenceSet a).gallaiEdmondsC = G.gallaiEdmondsC := by
  ext v
  simp only [mem_gallaiEdmondsC_iff, gallaiEdmondsD_deleteIncidenceSet ha,
    gallaiEdmondsA_deleteIncidenceSet ha, mem_insert_iff, mem_sdiff, mem_singleton_iff, not_or,
    not_and, not_not]
  constructor
  · rintro ⟨⟨hva, hvD⟩, hvA⟩
    exact ⟨hvD, fun h ↦ hva (hvA h)⟩
  · rintro ⟨hvD, hvA⟩
    exact ⟨⟨fun h ↦ hvA (h ▸ ha), hvD⟩, fun h ↦ absurd h hvA⟩

/-- To prove a property of finite graphs, it suffices to prove it when `A(G)` is empty and to
recover it for `G` from the graph obtained by isolating any vertex in `A(G)`. -/
theorem gallaiEdmondsA_induction_on (G : SimpleGraph V) {P : SimpleGraph V → Prop}
    (hbase : ∀ H, H.gallaiEdmondsA = ∅ → P H)
    (hstep : ∀ H a, a ∈ H.gallaiEdmondsA → P (H.deleteIncidenceSet a) → P H) : P G := by
  induction hn : G.gallaiEdmondsA.ncard using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    obtain hA | ⟨a, ha⟩ := G.gallaiEdmondsA.eq_empty_or_nonempty
    · exact hbase G hA
    · have hlt : (G.deleteIncidenceSet a).gallaiEdmondsA.ncard < n := by
        rw [gallaiEdmondsA_deleteIncidenceSet ha, ← hn]
        exact ncard_sdiff_singleton_lt_of_mem ha
      exact hstep G a ha (ih _ hlt _ rfl)

end Stability

end SimpleGraph
