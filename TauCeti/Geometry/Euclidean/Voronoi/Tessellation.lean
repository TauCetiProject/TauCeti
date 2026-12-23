/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.LocallyFinite
public import TauCeti.Geometry.Convex.Tessellation.Basic
public import TauCeti.Geometry.Euclidean.Voronoi.Cell
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Convex.Exposed

/-!
# The Voronoi tessellation

This file proves that the Voronoi cells of a locally finite set of points whose convex hull is
the whole space form a face-to-face tessellation (`TauCeti.isTessellation_voronoiTess`,
`TauCeti.isFaceToFace_voronoiTess`); its cells correspond one to one to the points, by
`TauCeti.bijOn_voronoiCellNC` of `TauCeti.Geometry.Euclidean.Voronoi.Cell`. In a proper space,
for instance `ℝ^d`, a set is locally finite, meeting every bounded set in finitely many points,
exactly when it is closed and discrete; the statements use the latter hypotheses. The proof
assembles the following properties of the cells, which go beyond the convexity, closedness,
covering and disjointness of interiors proved in `TauCeti.Geometry.Euclidean.Voronoi.Cell`, and
each of which holds under the hypotheses stated with it.

* *Local finiteness.* Let `A` be a closed discrete set of a proper space, for instance a locally
  finite set of points of `ℝ^d`. A point of the cell of `x` is at least as close to `x` as to a
  fixed point of `A`, so the nuclei of the cells meeting a bounded set lie in a bounded set; only
  finitely many of them are points of `A`.
* *Nonempty interiors.* The cell of `x` is a neighbourhood of `x` when `x` is not an accumulation
  point of `A`, and in a metric space exactly then, so every cell of a point of a discrete set has
  nonempty interior.
* *Face-to-face.* In a real inner product space two cells of points `x, x'` of `A` meet in the
  points of the cell of `x` that are equidistant from `x` and `x'`. When the cells meet, these are
  the maximizers on the cell of `x` of the functional `⟪x' - x, ·⟫`, so the intersection is an
  exposed face of the cell of `x`; swapping `x` and `x'` shows it is one of the cell of `x'` too.

The same properties are stated for `TauCeti.voronoiTess A`, the set of the compact cells. For a
closed `A` in a proper real inner product space whose convex hull is the whole space, the compact
cells cover the space.

## Main results

* `TauCeti.finite_setOf_voronoiCellSet_inter_nonempty`, `TauCeti.locallyFinite_voronoiCellSet`,
  `TauCeti.locallyFinite_voronoiTess`: for a closed discrete `A` in a proper space, only finitely
  many cells meet a bounded set.
* `TauCeti.voronoiCellSet_mem_nhds_of_not_accPt`, `TauCeti.voronoiCellSet_mem_nhds_iff`,
  `TauCeti.voronoiCellSet_mem_nhds`,
  `TauCeti.interior_nonempty_of_mem_voronoiTess`: the cell of `x` is a neighbourhood of `x` when
  `x` is not an accumulation point of `A`, and in a metric space exactly then; the cells of a
  discrete set have nonempty interiors.
* `TauCeti.voronoiCellSet_inter_eq`, `TauCeti.isExposed_voronoiCellSet_inter`,
  `TauCeti.isExposed_inter_of_mem_voronoiTess`: two cells meet in an exposed face of the first
  cell (swap the cells and use `Set.inter_comm` for the second).
* `TauCeti.convex_of_mem_voronoiTess`, `TauCeti.disjoint_interior_of_mem_voronoiTess`: the compact
  cells are convex, and distinct ones have disjoint interiors in a strictly convex space.
* `TauCeti.iUnion_voronoiTess_eq_univ`: for a closed `A` in a proper real inner product space
  whose convex hull is the whole space, the compact cells cover the space.
* `TauCeti.isFaceToFace_voronoiTess`: the compact Voronoi cells of any set of a real inner product
  space are face-to-face.
* `TauCeti.isTessellation_voronoiTess`: for a closed discrete `A` in a proper real inner product
  space whose convex hull is the whole space, the compact Voronoi cells form a tessellation
  (Schneider–Weil, Theorem 10.2.1).

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 10.2.1,
  p. 471.
* S. N. Chiu, D. Stoyan, W. S. Kendall, J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §9.7.1, p. 376.
-/

public section

noncomputable section

open Metric Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

namespace TauCeti

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {A : Set X} {x x' : X}

/-- Two Voronoi cells of points `x, x'` of `A` meet in the points of the cell of `x` that are
equidistant from `x` and `x'`. -/
theorem voronoiCellSet_inter_eq (hx : x ∈ A) (hx' : x' ∈ A) :
    voronoiCellSet A x ∩ voronoiCellSet A x' =
      {y | y ∈ voronoiCellSet A x ∧ dist y x = dist y x'} := by
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_voronoiCellSet]
  refine ⟨fun ⟨h, h'⟩ ↦ ⟨h, le_antisymm (h x' hx') (h' x hx)⟩, fun ⟨h, he⟩ ↦ ⟨h, fun z hz ↦ ?_⟩⟩
  rw [← he]
  exact h z hz

/-- For a closed discrete set `A` of a proper space, only finitely many points of `A` have a
Voronoi cell meeting a given bounded set `K`. -/
theorem finite_setOf_voronoiCellSet_inter_nonempty [ProperSpace X] (hAd : IsDiscrete A)
    (hAc : IsClosed A) {K : Set X} (hK : Bornology.IsBounded K) :
    {x | x ∈ A ∧ (voronoiCellSet A x ∩ K).Nonempty}.Finite := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall a).1 hK
  -- the nucleus `x` of a cell meeting `K` at `y` satisfies `dist x a ≤ dist y x + dist y a`,
  -- and `dist y x ≤ dist y a ≤ R`
  refine (finite_isBounded_inter_isClosed hAd (isBounded_closedBall (x := a) (r := 2 * R))
    hAc).subset ?_
  rintro x ⟨hx, y, hy, hyK⟩
  refine ⟨?_, hx⟩
  have hya : dist y a ≤ R := hR hyK
  rw [mem_closedBall]
  linarith [dist_triangle_left x a y, mem_voronoiCellSet.1 hy a ha]

/-- The Voronoi cells of the points of a closed discrete set of a proper space form a locally
finite family. -/
theorem locallyFinite_voronoiCellSet [ProperSpace X] (hAd : IsDiscrete A) (hAc : IsClosed A) :
    LocallyFinite fun x : A ↦ voronoiCellSet A x := fun y ↦
  ⟨ball y 1, ball_mem_nhds y one_pos,
    (finite_setOf_voronoiCellSet_inter_nonempty hAd hAc isBounded_ball).preimage
      Subtype.val_injective.injOn |>.subset fun x hx ↦ ⟨x.property, hx⟩⟩

/-- The compact Voronoi cells of the points of a closed discrete set of a proper space form a
locally finite family. -/
theorem locallyFinite_voronoiTess [ProperSpace X] (hAd : IsDiscrete A) (hAc : IsClosed A) :
    LocallyFinite fun K : voronoiTess A ↦ (K : Set X) :=
  -- each compact cell is the cell of a point of `A`, so this family reindexes the one above
  (locallyFinite_voronoiCellSet hAd hAc).on_range.comp_injective
    (g := fun K ↦ ⟨K, let ⟨x, hx, h⟩ := mem_voronoiTess.1 K.property; ⟨⟨x, hx⟩, h.symm⟩⟩)
    fun _ _ h ↦ Subtype.val_injective (SetLike.coe_injective (congrArg Subtype.val h))

/-- The Voronoi cell of a point `x` that is not an accumulation point of `A` is a neighbourhood of
`x`. -/
theorem voronoiCellSet_mem_nhds_of_not_accPt (h : ¬ AccPt x (𝓟 A)) : voronoiCellSet A x ∈ 𝓝 x := by
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨U, hU, hUA⟩ := h
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  -- a point at distance less than `ε / 2` from `x` is closer to `x` than to any other point of
  -- `A`, which is at distance at least `ε` from `x`
  refine Filter.mem_of_superset (ball_mem_nhds x (half_pos hε)) fun y hy ↦
    mem_voronoiCellSet.2 fun z hz ↦ ?_
  rw [mem_ball] at hy
  by_cases hzε : z ∈ ball x ε
  · rw [hUA z ⟨hεU hzε, hz⟩]
  · rw [mem_ball, not_lt, dist_comm] at hzε
    linarith [dist_triangle x y z, dist_comm x y]

/-- The Voronoi cell of a point `x` of a discrete set `A` is a neighbourhood of `x`. -/
theorem voronoiCellSet_mem_nhds (hA : IsDiscrete A) (hx : x ∈ A) : voronoiCellSet A x ∈ 𝓝 x :=
  voronoiCellSet_mem_nhds_of_not_accPt <| by
    rw [AccPt, not_neBot]
    exact isDiscrete_iff_nhdsNE.1 hA x hx

/-- The compact Voronoi cells of the points of a discrete set have nonempty interiors. -/
theorem interior_nonempty_of_mem_voronoiTess (hA : IsDiscrete A) {K : NonemptyCompacts X}
    (hK : K ∈ voronoiTess A) : (interior (K : Set X)).Nonempty := by
  obtain ⟨x, hx, hKx⟩ := mem_voronoiTess.1 hK
  rw [hKx]
  exact ⟨x, mem_interior_iff_mem_nhds.2 (voronoiCellSet_mem_nhds hA hx)⟩

end PseudoMetric

/-- In a metric space, the Voronoi cell of `x` is a neighbourhood of `x` exactly when `x` is not
an accumulation point of `A`. -/
theorem voronoiCellSet_mem_nhds_iff {X : Type*} [MetricSpace X] {A : Set X} {x : X} :
    voronoiCellSet A x ∈ 𝓝 x ↔ ¬ AccPt x (𝓟 A) := by
  refine ⟨fun h hacc ↦ ?_, voronoiCellSet_mem_nhds_of_not_accPt⟩
  obtain ⟨z, ⟨hzC, hzA⟩, hzx⟩ := accPt_iff_nhds.1 hacc _ h
  exact hzx (eq_of_mem_of_mem_voronoiCellSet hzA hzC)

section StrictConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
  {A : Set E}

/-- In a strictly convex space, distinct compact Voronoi cells of points of `A` have disjoint
interiors. -/
theorem disjoint_interior_of_mem_voronoiTess {K L : NonemptyCompacts E} (hK : K ∈ voronoiTess A)
    (hL : L ∈ voronoiTess A) (hKL : K ≠ L) :
    Disjoint (interior (K : Set E)) (interior (L : Set E)) := by
  obtain ⟨x, hx, hKx⟩ := mem_voronoiTess.1 hK
  obtain ⟨x', hx', hLx'⟩ := mem_voronoiTess.1 hL
  have hne : x ≠ x' := by
    rintro rfl
    exact hKL (SetLike.coe_injective (hKx.trans hLx'.symm))
  rw [hKx, hLx']
  exact (disjoint_interior_voronoiCellSet hx hx' hne).mono_right interior_subset

end StrictConvex

section InnerProduct

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Set E} {x x' : E}

/-- The two Voronoi cells of points `x, x'` of `A` meet in an exposed face of the cell of `x`:
when they meet at all, their intersection is the set of maximizers on the cell of `x` of the
functional `⟪x' - x, ·⟫`. -/
theorem isExposed_voronoiCellSet_inter (hx : x ∈ A) (hx' : x' ∈ A) :
    IsExposed ℝ (voronoiCellSet A x) (voronoiCellSet A x ∩ voronoiCellSet A x') := by
  -- on the cell of `x` the functional is at most `(‖x'‖ ^ 2 - ‖x‖ ^ 2) / 2`, and it is strictly
  -- smaller exactly at the points strictly closer to `x` than to `x'`
  have hle {y : E} (hy : y ∈ voronoiCellSet A x) : ⟪x' - x, y⟫ ≤ (‖x'‖ ^ 2 - ‖x‖ ^ 2) / 2 := by
    rw [voronoiCellSet_eq_biInter_le_inner A x 0] at hy
    have h := mem_iInter₂.1 hy x' hx'
    simp only [mem_ofPred_eq, sub_zero] at h
    rw [← neg_sub x x', inner_neg_left, real_inner_comm]
    linarith
  have hlt {y : E} : dist y x < dist y x' ↔ ⟪x' - x, y⟫ < (‖x'‖ ^ 2 - ‖x‖ ^ 2) / 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_lt_norm_sub_iff_inner_sub_lt (c := 0)]
    simp only [sub_zero]
    rw [real_inner_comm]
  have heq {y : E} (hy : y ∈ voronoiCellSet A x) :
      dist y x = dist y x' ↔ ⟪x' - x, y⟫ = (‖x'‖ ^ 2 - ‖x‖ ^ 2) / 2 :=
    ⟨fun h ↦ (hle hy).antisymm (not_lt.1 fun h' ↦ (hlt.2 h').ne h),
      fun h ↦ (mem_voronoiCellSet.1 hy x' hx').antisymm (not_lt.1 fun h' ↦ (hlt.1 h').ne h)⟩
  rw [voronoiCellSet_inter_eq hx hx']
  convert (innerSL ℝ (x' - x)).toContinuousAffineMap.isExposed_setOf_eq_of_le
    (c := (‖x'‖ ^ 2 - ‖x‖ ^ 2) / 2) (fun y hy ↦ hle hy) using 1
  ext y
  simp only [mem_ofPred_eq, ContinuousLinearMap.coe_toContinuousAffineMap, innerSL_apply_apply]
  exact and_congr_right heq

/-- Two compact Voronoi cells of points of `A` meet in an exposed face of the first cell `K`.
Swapping `K` and `L` and using `Set.inter_comm` gives exposure in `L`, so the Voronoi cells are
face-to-face. -/
theorem isExposed_inter_of_mem_voronoiTess {K L : NonemptyCompacts E} (hK : K ∈ voronoiTess A)
    (hL : L ∈ voronoiTess A) : IsExposed ℝ (K : Set E) (K ∩ L) := by
  obtain ⟨x, hx, hKx⟩ := mem_voronoiTess.1 hK
  obtain ⟨x', hx', hLx'⟩ := mem_voronoiTess.1 hL
  rw [hKx, hLx']
  exact isExposed_voronoiCellSet_inter hx hx'

/-- The compact Voronoi cells of the points of `A` are convex. -/
theorem convex_of_mem_voronoiTess {K : NonemptyCompacts E} (hK : K ∈ voronoiTess A) :
    Convex ℝ (K : Set E) := by
  obtain ⟨x, -, hKx⟩ := mem_voronoiTess.1 hK
  rw [hKx]
  exact convex_voronoiCellSet A x

/-- In a proper real inner product space, for instance a finite-dimensional one, the compact
Voronoi cells of the points of a closed set `A` whose convex hull is the whole space cover the
space: every cell is then compact. -/
theorem iUnion_voronoiTess_eq_univ [ProperSpace E] (hAc : IsClosed A)
    (hconv : convexHull ℝ A = univ) : ⋃ K ∈ voronoiTess A, (K : Set E) = univ := by
  have hne : A.Nonempty := convexHull_nonempty_iff.1 (hconv ▸ univ_nonempty)
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, hx, hy⟩ := exists_mem_voronoiCellSet hAc hne y
  have hc : IsCompact (voronoiCellSet A x) :=
    isCompact_voronoiCellSet (by rw [hconv, interior_univ]; exact mem_univ x)
  exact mem_iUnion₂.2 ⟨_, voronoiCellNC_mem_voronoiTess hx hc, (coe_voronoiCellNC hc).symm ▸ hy⟩

/-- The compact Voronoi cells of the points of any set `A` of a real inner product space are
face-to-face: two of them meet, if at all, in an exposed face of each. -/
theorem isFaceToFace_voronoiTess (A : Set E) : IsFaceToFace (voronoiTess A) :=
  isFaceToFace_iff.2 fun _ hK _ hL ↦ isExposed_inter_of_mem_voronoiTess hK hL

end InnerProduct

/-- **The Voronoi tessellation.** In a proper real inner product space, for instance `ℝ^d`, the
Voronoi cells of the points of a closed discrete set `A` whose convex hull is the whole space form
a tessellation. Every cell is then compact, so `TauCeti.voronoiTess A` consists of the cells of all
points of `A`, distinct points having distinct cells (`TauCeti.bijOn_voronoiCellNC`), and the
tessellation is face-to-face (`TauCeti.isFaceToFace_voronoiTess`). -/
theorem isTessellation_voronoiTess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {A : Set E} (hAd : IsDiscrete A) (hAc : IsClosed A)
    (hconv : convexHull ℝ A = univ) : IsTessellation (voronoiTess A) where
  locallyFinite := locallyFinite_voronoiTess hAd hAc
  convex _ hK := convex_of_mem_voronoiTess hK
  interior_nonempty _ hK := interior_nonempty_of_mem_voronoiTess hAd hK
  biUnion_eq_univ := iUnion_voronoiTess_eq_univ hAc hconv
  pairwise_disjoint_interior _ hK _ hL hKL := disjoint_interior_of_mem_voronoiTess hK hL hKL

end TauCeti
