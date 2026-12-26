/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Geometry.Euclidean.Voronoi.Strict

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Voronoi cells

The Voronoi cell of a point `x` with respect to a set `A` of a pseudometric space consists of the
points that are at least as close to `x` as to every point of `A`. This file develops the closed
cells of an arbitrary set of nuclei: they are closed, they cover the space when `A` is a nonempty
closed subset of a proper space, and in a metric space distinct nuclei have distinct cells. In a
strictly convex real normed space the interior of the cell of `x` consists of points strictly
closer to `x` than to every other nucleus, so the cells of distinct nuclei overlap only in their
boundaries. In a real inner product space the cells are intersections of closed half-spaces,
hence convex; in a complete space the cell of a point in the interior of the convex hull of `A` is
bounded, by the uniform boundedness principle, and in a proper space it is compact.

## Main definitions

* `TauCeti.voronoiCellSet A x`: the Voronoi cell `{y | ∀ z ∈ A, dist y x ≤ dist y z}`.
* `TauCeti.voronoiCellNC A x`: the Voronoi cell as a nonempty compact set when it is compact, and
  `{x}` otherwise.
* `TauCeti.voronoiTess A`: the set of the nonempty compact sets that are Voronoi cells of points
  of `A`.

## Main results

* `TauCeti.isClosed_voronoiCellSet`, `TauCeti.mem_voronoiCellSet_self`,
  `TauCeti.voronoiCellSet_anti`: the cell is closed, contains its nucleus and decreases in `A`.
* `TauCeti.iUnion_voronoiCellSet_eq_univ`: the cells of the points of a nonempty closed subset of
  a proper space cover the space.
* `TauCeti.voronoiCellSet_injOn`, `TauCeti.bijOn_voronoiCellNC`: in a metric space, distinct
  points of `A` have distinct cells, so when every cell is compact the points of `A` correspond
  one to one to the sets in `TauCeti.voronoiTess A`.
* `TauCeti.dist_lt_dist_of_mem_interior_voronoiCellSet`,
  `TauCeti.disjoint_interior_voronoiCellSet`: in a strictly convex space, an interior point of the
  cell of `x` is strictly closer to `x` than to every other point of `A`, and the interior of the
  cell of `x ∈ A` does not meet the cell of another point of `A`.
* `TauCeti.interior_voronoiCellSet_range`: for finitely many distinct nuclei the interior of the
  cell is the strict Voronoi cell `TauCeti.strictVoronoiCell`.
* `TauCeti.voronoiCellSet_eq_biInter_le_inner`, `TauCeti.convex_voronoiCellSet`: in a real
  inner product space the cell is an intersection of closed half-spaces, hence convex.
* `TauCeti.isBounded_voronoiCellSet`, `TauCeti.isCompact_voronoiCellSet`: the cell of a point in
  the interior of the convex hull of `A` is bounded in a complete space and compact in a proper
  space, for instance a finite-dimensional one; in particular every cell is then compact when the
  convex hull of `A` is the whole space.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, §10.2, pp. 470–472
  (the boundedness criterion before Theorem 10.2.1).
* G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  (9.12), p. 87.
-/

public section

noncomputable section

open Metric Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

namespace TauCeti

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {A B : Set X} {x x' y z : X}

/-- The **Voronoi cell** of `x` with respect to `A`: the points at least as close to `x` as to
every point of `A`. The point `x` need not belong to `A`. -/
def voronoiCellSet (A : Set X) (x : X) : Set X :=
  {y | ∀ z ∈ A, dist y x ≤ dist y z}

/-- The defining formula of the Voronoi cell. -/
theorem voronoiCellSet_def (A : Set X) (x : X) :
    voronoiCellSet A x = {y | ∀ z ∈ A, dist y x ≤ dist y z} := (rfl)

/-- A point lies in the Voronoi cell of `x` exactly when it is at least as close to `x` as to
every point of `A`. -/
@[simp]
theorem mem_voronoiCellSet : y ∈ voronoiCellSet A x ↔ ∀ z ∈ A, dist y x ≤ dist y z := Iff.rfl

/-- For a nonempty `A`, a point `y` lies in the Voronoi cell of `x` exactly when its distance to
`x` is at most its distance to `A`. -/
theorem mem_voronoiCellSet_iff_le_infDist (hA : A.Nonempty) :
    y ∈ voronoiCellSet A x ↔ dist y x ≤ infDist y A := by
  rw [mem_voronoiCellSet, le_infDist hA]

/-- Every point lies in its own Voronoi cell. -/
theorem mem_voronoiCellSet_self (A : Set X) (x : X) : x ∈ voronoiCellSet A x := fun z _ ↦ by
  rw [dist_self]
  exact dist_nonneg

/-- The Voronoi cell is the intersection, over the points `z` of `A`, of the sets of points at
least as close to `x` as to `z`. -/
theorem voronoiCellSet_eq_biInter (A : Set X) (x : X) :
    voronoiCellSet A x = ⋂ z ∈ A, {y | dist y x ≤ dist y z} := by
  ext y
  simp only [mem_voronoiCellSet, mem_iInter, mem_ofPred_eq]

/-- Voronoi cells are closed. -/
theorem isClosed_voronoiCellSet (A : Set X) (x : X) : IsClosed (voronoiCellSet A x) := by
  rw [voronoiCellSet_eq_biInter]
  exact isClosed_biInter fun z _ ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- The Voronoi cell of `x` decreases when points are added to `A`. -/
theorem voronoiCellSet_anti (h : A ⊆ B) (x : X) : voronoiCellSet B x ⊆ voronoiCellSet A x :=
  fun _ hy z hz ↦ hy z (h hz)

/-- With respect to the empty set every Voronoi cell is the whole space. -/
@[simp]
theorem voronoiCellSet_empty (x : X) : voronoiCellSet (∅ : Set X) x = univ := by
  ext y
  simp

/-- The Voronoi cell with respect to a union is the intersection of the Voronoi cells. -/
theorem voronoiCellSet_union (A B : Set X) (x : X) :
    voronoiCellSet (A ∪ B) x = voronoiCellSet A x ∩ voronoiCellSet B x := by
  ext y
  simp only [mem_voronoiCellSet, mem_union, mem_inter_iff, or_imp, forall_and]

/-- Every point of a proper space lies in the Voronoi cell of some point of a nonempty closed
set `A`: a nearest point of `A`. -/
theorem exists_mem_voronoiCellSet [ProperSpace X] (hA : IsClosed A) (hne : A.Nonempty) (y : X) :
    ∃ x ∈ A, y ∈ voronoiCellSet A x := by
  obtain ⟨x, hx, hxy⟩ := hA.exists_infDist_eq_dist hne y
  exact ⟨x, hx, (mem_voronoiCellSet_iff_le_infDist hne).2 hxy.ge⟩

/-- The Voronoi cells of the points of a nonempty closed subset of a proper space cover the
space. -/
theorem iUnion_voronoiCellSet_eq_univ [ProperSpace X] (hA : IsClosed A) (hne : A.Nonempty) :
    ⋃ x ∈ A, voronoiCellSet A x = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  simpa only [mem_iUnion₂, exists_prop] using exists_mem_voronoiCellSet hA hne y

/-- A strict Voronoi cell of a family of nuclei is contained in the Voronoi cell of its nucleus
with respect to the set of all the nuclei. -/
theorem strictVoronoiCell_subset_voronoiCellSet {ι : Type*} (p : ι → X) (i : ι) :
    strictVoronoiCell p i ⊆ voronoiCellSet (range p) (p i) := by
  rintro y hy _ ⟨j, rfl⟩
  rcases eq_or_ne j i with rfl | hji
  · exact le_rfl
  · exact (mem_strictVoronoiCell.1 hy j hji).le

/-- The Voronoi cell as a nonempty compact set when it is compact, and `{x}` otherwise. -/
def voronoiCellNC (A : Set X) (x : X) : NonemptyCompacts X :=
  open Classical in
  if h : IsCompact (voronoiCellSet A x) then
    ⟨⟨voronoiCellSet A x, h⟩, ⟨x, mem_voronoiCellSet_self A x⟩⟩
  else {x}

/-- When the Voronoi cell is compact, `voronoiCellNC A x` is the Voronoi cell. -/
theorem coe_voronoiCellNC (h : IsCompact (voronoiCellSet A x)) :
    (voronoiCellNC A x : Set X) = voronoiCellSet A x := by
  simp only [voronoiCellNC, h, ↓reduceDIte]
  exact (NonemptyCompacts.coe_mk _ _).trans (Compacts.coe_mk _ _)

/-- When the Voronoi cell is not compact, `voronoiCellNC A x` is the singleton `{x}`. -/
theorem voronoiCellNC_of_not_isCompact (h : ¬ IsCompact (voronoiCellSet A x)) :
    voronoiCellNC A x = {x} := by
  simp only [voronoiCellNC, h, ↓reduceDIte]

/-- The nucleus `x` belongs to `voronoiCellNC A x`, whether or not the cell is compact. -/
theorem mem_voronoiCellNC_self (A : Set X) (x : X) : x ∈ voronoiCellNC A x := by
  by_cases h : IsCompact (voronoiCellSet A x)
  · rw [← SetLike.mem_coe, coe_voronoiCellNC h]
    exact mem_voronoiCellSet_self A x
  · rw [voronoiCellNC_of_not_isCompact h]
    exact mem_singleton x

/-- The set of the nonempty compact sets that are Voronoi cells of points of `A`. Points of `A`
whose cell is not compact contribute nothing. -/
def voronoiTess (A : Set X) : Set (NonemptyCompacts X) :=
  {K | ∃ x ∈ A, (K : Set X) = voronoiCellSet A x}

/-- A nonempty compact set belongs to `voronoiTess A` exactly when it is the Voronoi cell of a
point of `A`. -/
@[simp]
theorem mem_voronoiTess {K : NonemptyCompacts X} :
    K ∈ voronoiTess A ↔ ∃ x ∈ A, (K : Set X) = voronoiCellSet A x := Iff.rfl

/-- The compact Voronoi cell of a point of `A` belongs to `voronoiTess A`. -/
theorem voronoiCellNC_mem_voronoiTess (hx : x ∈ A) (h : IsCompact (voronoiCellSet A x)) :
    voronoiCellNC A x ∈ voronoiTess A :=
  ⟨x, hx, coe_voronoiCellNC h⟩

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {A : Set X} {x x' : X}

/-- The only point of `A` in the Voronoi cell of `x` is `x` itself. -/
theorem eq_of_mem_of_mem_voronoiCellSet (hx' : x' ∈ A) (h : x' ∈ voronoiCellSet A x) :
    x' = x := by
  have h0 := h x' hx'
  rw [dist_self] at h0
  exact dist_le_zero.1 h0

/-- Distinct points of `A` have distinct Voronoi cells. -/
theorem voronoiCellSet_injOn (A : Set X) : InjOn (voronoiCellSet A) A := fun _ _ x' hx' h ↦
  (eq_of_mem_of_mem_voronoiCellSet hx' (h ▸ mem_voronoiCellSet_self A x')).symm

/-- When every point of `A` has a compact Voronoi cell, `voronoiCellNC A` is a bijection from `A`
onto `voronoiTess A`: every compact cell is the cell of exactly one point of `A`. -/
theorem bijOn_voronoiCellNC (hc : ∀ x ∈ A, IsCompact (voronoiCellSet A x)) :
    BijOn (voronoiCellNC A) A (voronoiTess A) := by
  refine ⟨fun x hx ↦ voronoiCellNC_mem_voronoiTess hx (hc x hx), fun x hx x' hx' h ↦ ?_, ?_⟩
  · refine voronoiCellSet_injOn A hx hx' ?_
    rw [← coe_voronoiCellNC (hc x hx), ← coe_voronoiCellNC (hc x' hx'), h]
  · rintro K ⟨x, hx, hKx⟩
    exact ⟨x, hx, SetLike.coe_injective ((coe_voronoiCellNC (hc x hx)).trans hKx.symm)⟩

end Metric

section StrictConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
  {A : Set E} {x x' y z : E}

/-- In a strictly convex space, an interior point of the Voronoi cell of `x` is strictly closer
to `x` than to every other point of `A`. -/
theorem dist_lt_dist_of_mem_interior_voronoiCellSet (hy : y ∈ interior (voronoiCellSet A x))
    (hz : z ∈ A) (hzx : z ≠ x) : dist y x < dist y z := by
  refine lt_of_le_of_ne (interior_subset hy z hz) fun heq ↦ hzx ?_
  -- move from `y` a little towards `z`, staying in the cell
  have hcont : Continuous fun t : ℝ ↦ y + t • (z - y) := by fun_prop
  have hmem : voronoiCellSet A x ∈ 𝓝 (y + (0 : ℝ) • (z - y)) := by
    rw [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.1 hy
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • (z - y) ∈ voronoiCellSet A x :=
    nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds hmem)
  obtain ⟨t, ht, ht0, ht1⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have h1 : dist (y + t • (z - y)) z = (1 - t) * dist y z := by
    have he : y + t • (z - y) - z = (1 - t) • (y - z) := by module
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm]
  have h2 : y + t • (z - y) - x = (y - x) - t • (y - z) := by module
  have h3 := ht z hz
  rw [h1, dist_eq_norm, h2] at h3
  -- by strict convexity the triangle inequality is strict unless `y - x` and `y - z` agree
  by_contra hne
  have hray : ¬ SameRay ℝ (y - x) (t • (y - z)) := fun h ↦ hne <| by
    have h' : SameRay ℝ (y - x) (y - z) :=
      h.trans (SameRay.sameRay_pos_smul_left _ ht0) fun h0 ↦
        Or.inr ((smul_eq_zero_iff_right ht0.ne').1 h0)
    have := (sameRay_iff_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, heq])).1 h'
    exact (sub_right_injective this).symm
  have h4 := lt_of_abs_lt (abs_lt_norm_sub_of_not_sameRay hray)
  rw [norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm, ← dist_eq_norm, heq] at h4
  linarith

/-- In a strictly convex space, the interior of the Voronoi cell of a point `x ∈ A` does not meet
the Voronoi cell of another point of `A`. In particular the interiors of the cells of distinct
points of `A` are disjoint. -/
theorem disjoint_interior_voronoiCellSet (hx : x ∈ A) (hx' : x' ∈ A) (hne : x ≠ x') :
    Disjoint (interior (voronoiCellSet A x)) (voronoiCellSet A x') :=
  disjoint_left.2 fun _ hy hy' ↦
    (dist_lt_dist_of_mem_interior_voronoiCellSet hy hx' hne.symm).not_ge (hy' x hx)

/-- In a strictly convex space, for finitely many distinct nuclei the interior of the Voronoi
cell of a nucleus is its strict Voronoi cell. -/
theorem interior_voronoiCellSet_range {ι : Type*} [Finite ι] {p : ι → E}
    (hp : Function.Injective p) (i : ι) :
    interior (voronoiCellSet (range p) (p i)) = strictVoronoiCell p i :=
  Subset.antisymm
    (fun _ hy ↦ mem_strictVoronoiCell.2 fun j hji ↦
      dist_lt_dist_of_mem_interior_voronoiCellSet hy (mem_range_self j) (hp.ne hji))
    (interior_maximal (strictVoronoiCell_subset_voronoiCellSet p i) (isOpen_strictVoronoiCell p i))

end StrictConvex

section InnerProduct

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Set E}
  {x y z : E}

/-- The Voronoi cell of `x` is an intersection of closed half-spaces, written relative to an
arbitrary basepoint `c`: the half-space of `z ∈ A` is bounded by the perpendicular bisector of
`x` and `z`. -/
theorem voronoiCellSet_eq_biInter_le_inner (A : Set E) (x c : E) :
    voronoiCellSet A x =
      ⋂ z ∈ A, {y | (‖x - c‖ ^ 2 - ‖z - c‖ ^ 2) / 2 ≤ ⟪y - c, x - z⟫} := by
  ext y
  simp only [mem_voronoiCellSet, mem_iInter, mem_ofPred_eq, dist_eq_norm, ← not_lt,
    norm_sub_lt_norm_sub_iff_inner_sub_lt (c := c)]

/-- A point `y` of the Voronoi cell of `x` satisfies `⟪y - x, z - x⟫ ≤ ‖z - x‖ ^ 2 / 2` for every
`z ∈ A`: it lies on the side of `x` of the perpendicular bisector of `x` and `z`. -/
theorem inner_sub_le_of_mem_voronoiCellSet (hy : y ∈ voronoiCellSet A x) (hz : z ∈ A) :
    ⟪y - x, z - x⟫ ≤ ‖z - x‖ ^ 2 / 2 := by
  rw [voronoiCellSet_eq_biInter_le_inner A x x] at hy
  have h := mem_iInter₂.1 hy z hz
  rw [mem_ofPred_eq, sub_self, norm_zero, ← neg_sub z x, inner_neg_right] at h
  linarith

/-- Voronoi cells in a real inner product space are convex. -/
theorem convex_voronoiCellSet (A : Set E) (x : E) : Convex ℝ (voronoiCellSet A x) := by
  simp only [voronoiCellSet_eq_biInter_le_inner A x 0, sub_zero]
  exact convex_iInter₂ fun z _ ↦ convex_setOf_le_inner (x - z) _

/-- For `z` in the convex hull of `A`, the functional `y ↦ ⟪y - x, z - x⟫` is bounded above on the
Voronoi cell of `x`. -/
private theorem exists_forall_inner_sub_le (hz : z ∈ convexHull ℝ A) :
    ∃ C : ℝ, ∀ y ∈ voronoiCellSet A x, ⟪y - x, z - x⟫ ≤ C := by
  refine convexHull_min (t := {z | ∃ C : ℝ, ∀ y ∈ voronoiCellSet A x, ⟪y - x, z - x⟫ ≤ C})
    (fun z hz ↦ ⟨‖z - x‖ ^ 2 / 2, fun y hy ↦ inner_sub_le_of_mem_voronoiCellSet hy hz⟩) ?_ hz
  rintro z₁ ⟨C₁, h₁⟩ z₂ ⟨C₂, h₂⟩ a b ha hb hab
  refine ⟨a * C₁ + b * C₂, fun y hy ↦ ?_⟩
  have he : a • z₁ + b • z₂ - x = a • (z₁ - x) + b • (z₂ - x) := by
    nth_rewrite 1 [← one_smul ℝ x]
    rw [← hab]
    module
  rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ y hy) ha)
    (mul_le_mul_of_nonneg_left (h₂ y hy) hb)

/-- In a complete real inner product space, the Voronoi cell of a point `x` in the interior of
the convex hull of `A` is bounded. In particular all cells are bounded when the convex hull of
`A` is the whole space. -/
theorem isBounded_voronoiCellSet [CompleteSpace E] (hx : x ∈ interior (convexHull ℝ A)) :
    Bornology.IsBounded (voronoiCellSet A x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  -- every functional `y ↦ ⟪y - x, w⟫` is bounded above on the cell
  have key (w : E) : ∃ C : ℝ, ∀ y ∈ voronoiCellSet A x, ⟪y - x, w⟫ ≤ C := by
    have hδ : 0 < ε / (2 * (‖w‖ + 1)) := by positivity
    have hmem : x + (ε / (2 * (‖w‖ + 1))) • w ∈ ball x ε := by
      simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
      field_simp
      nlinarith [norm_nonneg w]
    obtain ⟨C, hC⟩ := exists_forall_inner_sub_le (x := x) (hball hmem)
    refine ⟨C / (ε / (2 * (‖w‖ + 1))), fun y hy ↦ (le_div_iff₀' hδ).2 ?_⟩
    have h := hC y hy
    rwa [add_sub_cancel_left, real_inner_smul_right] at h
  -- by the uniform boundedness principle the vectors `y - x` are bounded
  have hpt (w : E) : ∃ C : ℝ, ∀ y : voronoiCellSet A x, ‖innerSL ℝ ((y : E) - x) w‖ ≤ C := by
    obtain ⟨C₁, h₁⟩ := key w
    obtain ⟨C₂, h₂⟩ := key (-w)
    refine ⟨max C₁ C₂, fun y ↦ ?_⟩
    have h1 := h₁ y y.property
    have h2 := h₂ y y.property
    rw [inner_neg_right] at h2
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], h1.trans (le_max_left C₁ C₂)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine (isBounded_iff_subset_closedBall x).2 ⟨C, fun y hy ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm, ← innerSL_apply_norm (𝕜 := ℝ)]
  exact hC ⟨y, hy⟩

/-- In a proper real inner product space, for instance a finite-dimensional one, the Voronoi
cell of a point `x` in the interior of the convex hull of `A` is compact. In particular all cells
are compact when the convex hull of `A` is the whole space. -/
theorem isCompact_voronoiCellSet [ProperSpace E] (hx : x ∈ interior (convexHull ℝ A)) :
    IsCompact (voronoiCellSet A x) :=
  isCompact_of_isClosed_isBounded (isClosed_voronoiCellSet A x) (isBounded_voronoiCellSet hx)

end InnerProduct

end TauCeti
