/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Diagram
public import TauCeti.AlgebraicTopology.Persistence.DegreeZero
public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Basic
import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Minimax
import TauCeti.Data.Set.Card

/-!
# Zero-dimensional persistence and single linkage

For a finite nonempty family `x` of points of a pseudometric space, let `T` be a minimum spanning
tree of the complete graph on the indices, weighted by the distances. The connected components of
the Vietoris–Rips complex of `x` at scale `t ≥ 0`, whose edges are the pairs at distance at most
`2 t`, are the clusters of single-linkage clustering at that scale. By the minimax property of
minimum spanning trees they are the components left in `T` after deleting its edges longer than
`2 t`, so their number is one more than the number of these edges. This determines the rank
invariant and the persistence diagram of the Rips module in degree zero: all bars are born at `0`,
one is infinite, and the finite ones die at the halved positive edge lengths of `T`.

The weight is any function `w` on unordered pairs of indices with `w s(i, j) = d(x i, x j)`.

## Main results

* `TauCeti.edgeGraph_ripsComplex`: the edge graph of the Rips complex at scale `r` is the complete
  graph without the pairs at distance more than `2 r`.
* `TauCeti.rankInv_ripsModule_zero_eq`: the rank invariant in degree zero counts the edges of a
  minimum spanning tree that are longer than twice the scale, plus one.
* `TauCeti.rankDiagram_ripsModule_zero`: the degree-zero persistence diagram.

## References

* G. Carlsson, M. Vejdemo-Johansson, *Topological Data Analysis with Applications*, Cambridge
  University Press, 2022, §4.1, p. 94 (single linkage).
* T. K. Dey, Y. Wang, *Computational Topology for Data Analysis*, Cambridge University Press, 2022,
  the remark on minimum spanning forests after Theorem 3.18, p. 107, for lower-star filtrations.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace TauCeti

/-- If `w` gives every pair of indices the distance of the two points, the edge graph of the
Vietoris–Rips complex at scale `r` is the complete graph without the edges of weight above `2 r`. At
a negative scale both graphs have no edges. -/
theorem edgeGraph_ripsComplex {ι E : Type*} [PseudoMetricSpace E] {x : ι → E} {w : Sym2 ι → ℝ}
    [DecidableEq ι] (hw : ∀ i j, w s(i, j) = dist (x i) (x j)) (r : ℝ) :
    (ripsComplex x r).edgeGraph = (⊤ : SimpleGraph ι).deleteEdges (w ⁻¹' Set.Ioi (2 * r)) := by
  ext i j
  simp [hw]

section SingleLinkage

variable (R : Type) [Ring R] [StrongRankCondition R] {ι : Type} {E : Type*} [PseudoMetricSpace E]
  [Finite ι] [Nonempty ι] {x : ι → E} {w : Sym2 ι → ℝ} {T : SimpleGraph ι}

/-- **Zero-dimensional persistence is single linkage.** Let `x` be a finite nonempty family of
points and `T` a minimum spanning tree of the complete graph on its indices, weighted by the
distances `w s(i, j) = d(x i, x j)`. For `0 ≤ s ≤ t` the rank of `H₀(Rips(s)) → H₀(Rips(t))` is one
more than the number of edges of `T` of length greater than `2 t`. For `s = t` this is the number of
connected components of the Vietoris–Rips complex at scale `t`. -/
theorem rankInv_ripsModule_zero_eq (hw : ∀ i j, w s(i, j) = dist (x i) (x j))
    (hT : SimpleGraph.IsMinSpanningForest w T ⊤) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    rankInv (ripsModule R x 0) s t = {e ∈ T.edgeSet | 2 * t < w e}.encard + 1 := by
  classical
  have hset : T.edgeSet ∩ w ⁻¹' Set.Ioi (2 * t) = {e ∈ T.edgeSet | 2 * t < w e} := by
    ext e
    simp
  rw [ripsModule_def, rankInv_complexFiltrationModule_zero R _ hst
    fun v ↦ singleton_mem_ripsComplex.mpr hs, edgeGraph_ripsComplex hw,
    ENat.card_eq_coe_natCard, hT.card_connectedComponent_deleteEdges (IsUpperSet.Ioi _),
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr SimpleGraph.connected_top,
    Nat.cast_add, Nat.cast_one, (Set.toFinite _).cast_ncard_eq, hset]

/-- The bars of the degree-zero Rips module: `[0, ∞)` and, for each edge `e` of positive length,
`[0, w e / 2)`. -/
private def bar (w : Sym2 ι → ℝ) (T : SimpleGraph ι) :
    Option {e // e ∈ T.edgeSet ∧ 0 < w e} → Set ℝ
  | none => Set.Ici 0
  | some e => Set.Ico 0 (w e / 2)

omit [Finite ι] [Nonempty ι] in
/-- The bars are order-connected. -/
private theorem ordConnected_bar (j) : (bar w T j).OrdConnected := by
  cases j with
  | none => exact Set.ordConnected_Ici
  | some e => exact Set.ordConnected_Ico

omit [Finite ι] [Nonempty ι] in
/-- The infinite bar is born at `0`. -/
private theorem lowerEnd_bar_none : lowerEnd (bar w T none) = 0 := by
  rw [bar, lowerEnd_Ici, EReal.coe_zero]

omit [Finite ι] [Nonempty ι] in
/-- The infinite bar does not die. -/
private theorem upperEnd_bar_none : upperEnd (bar w T none) = ⊤ := by
  rw [bar, upperEnd_Ici]

omit [Finite ι] [Nonempty ι] in
/-- The bar of an edge is born at `0`. -/
private theorem lowerEnd_bar_some (e : {e // e ∈ T.edgeSet ∧ 0 < w e}) :
    lowerEnd (bar w T (some e)) = 0 := by
  rw [bar, lowerEnd_Ico (half_pos e.property.2), EReal.coe_zero]

omit [Finite ι] [Nonempty ι] in
/-- The bar of an edge dies at half its length. -/
private theorem upperEnd_bar_some (e : {e // e ∈ T.edgeSet ∧ 0 < w e}) :
    upperEnd (bar w T (some e)) = (w e / 2 : ℝ) := by
  rw [bar, upperEnd_Ico (half_pos e.property.2)]

/-- The sum of the interval modules of the bars. -/
private abbrev barModule (w : Sym2 ι → ℝ) (T : SimpleGraph ι) : PersistenceModule R :=
  ∐ fun j ↦ intervalModule R (bar w T j) (ordConnected_bar j)

omit [Nonempty ι] in
/-- There are finitely many bars, so their sum is `q`-tame. -/
private theorem isQTame_barModule : IsQTame (barModule R w T) :=
  isQTame_iff.mpr fun _ _ hst ↦ by
    rw [rankInv_sigma_intervalModule _ _ hst.le]
    exact Set.encard_lt_top_iff.mpr (Set.toFinite _)

/-- The degree-zero Rips module and the sum of the bars have the same rank invariant. -/
private theorem rankInv_ripsModule_zero_eq_barModule (hw : ∀ i j, w s(i, j) = dist (x i) (x j))
    (hT : SimpleGraph.IsMinSpanningForest w T ⊤) (s t : ℝ) :
    rankInv (ripsModule R x 0) s t = rankInv (barModule R w T) s t := by
  obtain hts | hst := lt_or_ge t s
  · rw [rankInv_eq_zero_of_gt _ hts, rankInv_eq_zero_of_gt _ hts]
  rw [rankInv_sigma_intervalModule _ _ hst]
  obtain hs | hs := lt_or_ge s 0
  · have hobj := ModuleCat.subsingleton_of_isZero (isZero_ripsModule_obj R x 0 hs)
    have hzero : rankInv (ripsModule R x 0) s t = 0 := nonpos_iff_eq_zero.mp <|
      (rankInv_le_rank_obj_left _ s t).trans_eq (by rw [rank_subsingleton', map_zero])
    rw [hzero, eq_comm, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun j hj ↦ hs.not_ge ?_
    cases j with
    | none => exact hj.1
    | some e => exact hj.1.1
  · have hnone : (none : Option {e // e ∈ T.edgeSet ∧ 0 < w e}) ∈
        {j | s ∈ bar w T j ∧ t ∈ bar w T j} := ⟨hs, hs.trans hst⟩
    rw [rankInv_ripsModule_zero_eq R hw hT hs hst,
      (Option.some_injective _).encard_eq_encard_preimage_add_one
        (by ext j; cases j <;> simp) hnone,
      ← Subtype.val_injective.encard_image]
    congr 2
    ext e
    refine ⟨fun ⟨he, hte⟩ ↦ ?_, ?_⟩
    · have hlt : t < w e / 2 := by linarith
      exact ⟨⟨e, he, by linarith⟩, ⟨⟨hs, hst.trans_lt hlt⟩, hs.trans hst, hlt⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.property.1, by linarith [he.2.2]⟩

omit [Finite ι] [Nonempty ι] in
/-- The finite bars with given endpoints are the edges with given half-length. -/
private theorem encard_preimage_some_bar (y : OffDiag) :
    (some ⁻¹' {j | lowerEnd (bar w T j) = y.val.1 ∧
      upperEnd (bar w T j) = y.val.2}).encard =
      {e ∈ T.edgeSet | ((0 : EReal), ((w e / 2 : ℝ) : EReal)) = y.val}.encard := by
  rw [← Subtype.val_injective.encard_image]
  congr 1
  ext e
  refine ⟨?_, fun ⟨he, hy⟩ ↦ ?_⟩
  · rintro ⟨e, he, rfl⟩
    rw [Set.mem_preimage, Set.mem_ofPred_eq, lowerEnd_bar_some, upperEnd_bar_some] at he
    exact ⟨e.property.1, Prod.ext he.1 he.2⟩
  · have hpos : 0 < w e / 2 := by
      have h := y.property
      rw [← hy] at h
      exact EReal.coe_pos.mp h
    refine ⟨⟨e, he, by linarith⟩, ?_, rfl⟩
    rw [Set.mem_preimage, Set.mem_ofPred_eq, lowerEnd_bar_some, upperEnd_bar_some]
    exact Prod.ext_iff.mp hy

omit [Nonempty ι] in
/-- The diagram of the sum of the bars counts the bars by their endpoints. -/
private theorem rankDiagram_barModule (y : OffDiag) :
    rankDiagram (barModule R w T) y =
      {j | lowerEnd (bar w T j) = y.val.1 ∧ upperEnd (bar w T j) = y.val.2}.encard :=
  rankDiagram_eq_encard_of_decomposition (isQTame_barModule R)
    { ι := _
      I := bar w T
      nonempty j := by
        cases j with
        | none => exact Set.nonempty_Ici
        | some e => exact Set.nonempty_Ico.mpr (half_pos e.property.2)
      ordConnected := ordConnected_bar
      iso := Iso.refl _ } y

open scoped Classical in
/-- **The degree-zero barcode of the Vietoris–Rips filtration.** Let `x` be a finite nonempty family
of points and `T` a minimum spanning tree of the complete graph on its indices, weighted by the
distances `w s(i, j) = d(x i, x j)`. The persistence diagram of the Rips module in degree zero has
one infinite bar `[0, ∞)` and, for each edge `e` of `T` of positive length, one bar born at `0` that
dies at half the length of `e`. Edges of length `0`, between equal or indistinguishable points, give
no bar. -/
theorem rankDiagram_ripsModule_zero (hw : ∀ i j, w s(i, j) = dist (x i) (x j))
    (hT : SimpleGraph.IsMinSpanningForest w T ⊤) :
    rankDiagram (ripsModule R x 0) =
      Diagram.ofMultiset ((Set.toFinite T.edgeSet).toFinset.val.map fun e ↦ (0, w e / 2)) +
        Pi.single ⟨(0, ⊤), EReal.zero_lt_top⟩ 1 := by
  rw [rankDiagram_congr (rankInv_ripsModule_zero_eq_barModule R hw hT)]
  funext y
  have hfinite : Diagram.ofMultiset
      ((Set.toFinite T.edgeSet).toFinset.val.map fun e ↦ (0, w e / 2)) y =
        {e ∈ T.edgeSet | ((0 : EReal), ((w e / 2 : ℝ) : EReal)) = y.val}.encard := by
    rw [Diagram.ofMultiset_apply, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
      ← Finset.card_def, ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_filter]
    simp [Function.comp_apply]
  rw [rankDiagram_barModule, Pi.add_apply, hfinite, ← encard_preimage_some_bar]
  by_cases hy : y = ⟨(0, ⊤), EReal.zero_lt_top⟩
  · subst hy
    rw [Pi.single_eq_same]
    exact (Option.some_injective _).encard_eq_encard_preimage_add_one (t := none)
      (by ext j; cases j <;> simp) ⟨lowerEnd_bar_none, upperEnd_bar_none⟩
  · rw [Pi.single_eq_of_ne hy, add_zero]
    refine (Set.encard_preimage_of_injective_subset_range (Option.some_injective _) ?_).symm
    rintro (_ | e) he
    · exact (hy (Subtype.ext (Prod.ext (he.1.symm.trans lowerEnd_bar_none)
        (he.2.symm.trans upperEnd_bar_none)))).elim
    · exact ⟨e, rfl⟩

end SingleLinkage

end TauCeti
