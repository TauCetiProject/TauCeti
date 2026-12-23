/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Paths with orthogonal increments

A path `x : ι → H` in a real inner product space, indexed by a preorder, *has orthogonal
increments* if `x b - x a` and `x c - x b` are orthogonal for all `a ≤ b ≤ c`. The increments over
`(a, b]` and `(c, d]` are then orthogonal when `b ≤ c`. If the index is linearly ordered, the inner
product of the increments over any two intervals `(a, b]` and `(c, d]` is the squared norm of the
increment over their intersection.

Orthogonality of the increments amounts to the additivity of their squared norms: a path has
orthogonal increments exactly when `‖x c - x a‖² = ‖x b - x a‖² + ‖x c - x b‖²` for `a ≤ b ≤ c`. In
particular, if `ι` is linearly ordered with measurable intervals and `μ` is a measure on `ι` such
that `‖x b - x a‖² = μ (a, b]` for all `a ≤ b`, then `x` has orthogonal increments, and the inner
product of two increments is the measure of the intersection of the two intervals.

## Main definitions

* `TauCeti.HasOrthogonalIncrements x`: the increments of `x` over consecutive intervals are
  orthogonal.

## Main statements

* `TauCeti.hasOrthogonalIncrements_iff`: the defining condition.
* `TauCeti.hasOrthogonalIncrements_iff_norm_sub_sq`: orthogonality of the increments is additivity
  of their squared norms.
* `TauCeti.HasOrthogonalIncrements.inner_sub_sub`: the inner product of two increments.
* `TauCeti.HasOrthogonalIncrements.of_enorm_sub_sq_eq_measure`,
  `TauCeti.inner_sub_sub_eq_measureReal`: the case where the squared norms of the increments are
  given by a measure.
* `TauCeti.norm_sum_bilin_sub_sq_eq_integral`: in that case, summing increments with coefficients is
  an isometry from step functions for the `L²(μ)` norm.
* `TauCeti.inner_lsmul_lsmul`: scalar multiplication multiplies inner products, so that the isometry
  applies to scalar coefficients.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Preorder

variable [Preorder ι]

/-- A path in a real inner product space **has orthogonal increments** if its increments over
consecutive intervals are orthogonal. -/
def HasOrthogonalIncrements (x : ι → H) : Prop :=
  ∀ ⦃a b c⦄, a ≤ b → b ≤ c → ⟪x b - x a, x c - x b⟫_ℝ = 0

variable {x : ι → H} {a b c d : ι}

/-- A path has orthogonal increments if and only if `x b - x a` and `x c - x b` are orthogonal for
all `a ≤ b ≤ c`. -/
theorem hasOrthogonalIncrements_iff :
    HasOrthogonalIncrements x ↔ ∀ ⦃a b c⦄, a ≤ b → b ≤ c → ⟪x b - x a, x c - x b⟫_ℝ = 0 :=
  (Iff.rfl)

/-- Orthogonality of the increments is additivity of their squared norms. -/
theorem hasOrthogonalIncrements_iff_norm_sub_sq :
    HasOrthogonalIncrements x ↔
      ∀ ⦃a b c⦄, a ≤ b → b ≤ c → ‖x c - x a‖ ^ 2 = ‖x b - x a‖ ^ 2 + ‖x c - x b‖ ^ 2 := by
  refine forall₅_congr fun a b c _ _ ↦ ?_
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero, add_comm (x b - x a),
    sub_add_sub_cancel]
  simp only [sq]

namespace HasOrthogonalIncrements

/-- The squared norms of the increments of a path with orthogonal increments are additive. -/
theorem norm_sub_sq (hx : HasOrthogonalIncrements x) (hab : a ≤ b) (hbc : b ≤ c) :
    ‖x c - x a‖ ^ 2 = ‖x b - x a‖ ^ 2 + ‖x c - x b‖ ^ 2 :=
  hasOrthogonalIncrements_iff_norm_sub_sq.1 hx hab hbc

/-- The increments of a path with orthogonal increments over two intervals, one of which ends
before the other starts, are orthogonal. -/
theorem inner_sub_sub_eq_zero (hx : HasOrthogonalIncrements x) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) : ⟪x b - x a, x d - x c⟫_ℝ = 0 := by
  rw [← sub_sub_sub_cancel_right (x d) (x c) (x b), inner_sub_right, hx hab (hbc.trans hcd),
    hx hab hbc, sub_zero]

/-- A path with orthogonal increments still has orthogonal increments after a monotone change of
time. -/
theorem comp_monotone {κ : Type*} [Preorder κ] {φ : κ → ι} (hx : HasOrthogonalIncrements x)
    (hφ : Monotone φ) : HasOrthogonalIncrements (x ∘ φ) :=
  fun _ _ _ hab hbc ↦ hx (hφ hab) (hφ hbc)

end HasOrthogonalIncrements

end Preorder

variable [LinearOrder ι] {x : ι → H} {a b c d : ι}

/-- The inner product of the increments over `(a, b]` and `(c, d]` of a path with orthogonal
increments is the squared norm of its increment over the intersection of the two intervals. -/
theorem HasOrthogonalIncrements.inner_sub_sub (hx : HasOrthogonalIncrements x) (hab : a ≤ b)
    (hcd : c ≤ d) :
    ⟪x b - x a, x d - x c⟫_ℝ = ‖x (max (max a c) (min b d)) - x (max a c)‖ ^ 2 := by
  wlog hac : a ≤ c generalizing a b c d
  · rw [real_inner_comm, this hcd hab (le_of_not_ge hac), max_comm c, min_comm d]
  rw [max_eq_right hac]
  rcases le_total b c with hbc | hcb
  · rw [hx.inner_sub_sub_eq_zero hab hbc hcd, max_eq_left ((min_le_left _ _).trans hbc)]
    simp
  have hcm : c ≤ min b d := le_min hcb hcd
  rw [max_eq_right hcm]
  -- split the two increments at `c` and at `m = min b d`
  set m := min b d
  have h₁ : ⟪x c - x a, x d - x c⟫_ℝ = 0 := hx hac hcd
  have h₂ : ⟪x b - x m, x d - x c⟫_ℝ = 0 := by
    rcases min_choice b d with h | h
    · simp [m, h]
    · rw [real_inner_comm, show m = d from h]
      exact hx hcd (h ▸ min_le_left b d)
  have h₃ : ⟪x m - x c, x d - x m⟫_ℝ = 0 := hx hcm (min_le_right _ _)
  calc ⟪x b - x a, x d - x c⟫_ℝ
      = ⟪x b - x m, x d - x c⟫_ℝ + ⟪x m - x c, x d - x c⟫_ℝ + ⟪x c - x a, x d - x c⟫_ℝ := by
        rw [← inner_add_left, ← inner_add_left, sub_add_sub_cancel, sub_add_sub_cancel]
    _ = ⟪x m - x c, x d - x m⟫_ℝ + ⟪x m - x c, x m - x c⟫_ℝ := by
        rw [h₁, h₂, zero_add, add_zero, ← inner_add_right, sub_add_sub_cancel]
    _ = ‖x m - x c‖ ^ 2 := by rw [h₃, zero_add, real_inner_self_eq_norm_sq]

/-! ### Squared norms of increments given by a measure -/

section Measure

variable [MeasurableSpace ι] {μ : Measure ι}

/-- If the squared norms of the increments of a path are the measures of the intervals, all these
measures are finite. -/
theorem measure_Ioc_ne_top_of_enorm_sub_sq_eq {E : Type*} [SeminormedAddCommGroup E] {x : ι → E}
    (h : ∀ a b, a ≤ b → ‖x b - x a‖ₑ ^ 2 = μ (Ioc a b)) (a b : ι) : μ (Ioc a b) ≠ ∞ := by
  rcases le_total a b with hab | hba
  · rw [← h a b hab]
    simp
  · simp [Ioc_eq_empty hba.not_gt]

/-- If the squared norms of the increments of a path are the measures of the intervals, they are
also the real measures of the intervals. -/
theorem norm_sub_sq_eq_measureReal {E : Type*} [SeminormedAddCommGroup E] {x : ι → E}
    (h : ∀ a b, a ≤ b → ‖x b - x a‖ₑ ^ 2 = μ (Ioc a b)) (hab : a ≤ b) :
    ‖x b - x a‖ ^ 2 = μ.real (Ioc a b) := by
  rw [measureReal_def, ← h a b hab]
  simp

variable [TopologicalSpace ι] [OrderClosedTopology ι] [OpensMeasurableSpace ι]

/-- A path has orthogonal increments as soon as the squared norms of its increments are the measures
of the intervals, for some measure. -/
theorem HasOrthogonalIncrements.of_enorm_sub_sq_eq_measure
    (h : ∀ a b, a ≤ b → ‖x b - x a‖ₑ ^ 2 = μ (Ioc a b)) : HasOrthogonalIncrements x := by
  refine hasOrthogonalIncrements_iff_norm_sub_sq.2 fun a b c hab hbc ↦ ?_
  rw [norm_sub_sq_eq_measureReal h hab, norm_sub_sq_eq_measureReal h hbc,
    norm_sub_sq_eq_measureReal h (hab.trans hbc), ← Ioc_union_Ioc_eq_Ioc hab hbc,
    measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (measure_Ioc_ne_top_of_enorm_sub_sq_eq h a b) (measure_Ioc_ne_top_of_enorm_sub_sq_eq h b c)]

/-- If the squared norms of the increments of a path are the measures of the intervals, the inner
product of two increments is the measure of the intersection of the two intervals. -/
theorem inner_sub_sub_eq_measureReal (h : ∀ a b, a ≤ b → ‖x b - x a‖ₑ ^ 2 = μ (Ioc a b))
    (hab : a ≤ b) (hcd : c ≤ d) :
    ⟪x b - x a, x d - x c⟫_ℝ = μ.real (Ioc a b ∩ Ioc c d) := by
  rw [(HasOrthogonalIncrements.of_enorm_sub_sq_eq_measure h).inner_sub_sub hab hcd,
    norm_sub_sq_eq_measureReal h (le_max_left _ _), Ioc_inter_Ioc]
  rcases le_total (max a c) (min b d) with h' | h'
  · rw [max_eq_right h']
  · rw [max_eq_left h', Ioc_self, Ioc_eq_empty h'.not_gt]

/-! ### The isometry for step functions -/

variable {κ E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [InnerProductSpace ℝ H] [InnerProductSpace ℝ E] in
/-- If the squared norms of the increments of a path are the measures of the intervals, the squared
norm of a step function on finitely many intervals is integrable. -/
theorem integrable_norm_sum_indicator_Ioc_sq
    (h : ∀ a b, a ≤ b → ‖x b - x a‖ₑ ^ 2 = μ (Ioc a b)) (S : Finset κ) (l u : κ → ι) (v : κ → E) :
    Integrable (fun s ↦ ‖∑ i ∈ S, (Ioc (l i) (u i)).indicator (fun _ ↦ v i) s‖ ^ 2) μ := by
  refine MemLp.integrable_norm_pow (p := 2) (memLp_finsetSum S fun i _ ↦ ?_) two_ne_zero
  exact memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (v i)
    (.inr (measure_Ioc_ne_top_of_enorm_sub_sq_eq h _ _))

/-- **Isometry for step functions.** Let `x` be a path with `‖x b - x a‖² = μ (a, b]` for `a ≤ b`,
and let `B` be a bilinear map which multiplies inner products. The sum of the increments of `x` over
finitely many intervals, possibly overlapping, paired by `B` with vectors `v i`, has for squared
norm the integral of the squared norm of the step function `∑ i, 1_{(l i, u i]} v i`. -/
theorem norm_sum_bilin_sub_sq_eq_integral (h : ∀ a b, a ≤ b → ‖x b - x a‖ₑ ^ 2 = μ (Ioc a b))
    {B : E →L[ℝ] H →L[ℝ] G} (hB : ∀ e e' y y', ⟪B e y, B e' y'⟫_ℝ = ⟪e, e'⟫_ℝ * ⟪y, y'⟫_ℝ)
    {S : Finset κ} {l u : κ → ι} (hlu : ∀ i ∈ S, l i ≤ u i) (v : κ → E) :
    ‖∑ i ∈ S, B (v i) (x (u i) - x (l i))‖ ^ 2 =
      ∫ s, ‖∑ i ∈ S, (Ioc (l i) (u i)).indicator (fun _ ↦ v i) s‖ ^ 2 ∂μ := by
  -- both sides are `∑ i, ∑ j, ⟪v i, v j⟫ * μ ((l i, u i] ∩ (l j, u j])`
  have hint (i j : κ) : Integrable
      ((Ioc (l i) (u i) ∩ Ioc (l j) (u j)).indicator fun _ ↦ ⟪v i, v j⟫_ℝ) μ :=
    (integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)).2 <|
      integrableOn_const (measure_ne_top_of_subset inter_subset_left
        (measure_Ioc_ne_top_of_enorm_sub_sq_eq h _ _))
  have hstep (s : ι) : ‖∑ i ∈ S, (Ioc (l i) (u i)).indicator (fun _ ↦ v i) s‖ ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S,
        (Ioc (l i) (u i) ∩ Ioc (l j) (u j)).indicator (fun _ ↦ ⟪v i, v j⟫_ℝ) s := by
    rw [norm_sum_sq_eq_re_sum_inner (𝕜 := ℝ), RCLike.re_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : s ∈ Ioc (l i) (u i) <;> by_cases hj : s ∈ Ioc (l j) (u j) <;>
      simp [hi, hj, -mem_Ioc]
  simp_rw [hstep]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j,
    norm_sum_sq_eq_re_sum_inner (𝕜 := ℝ), RCLike.re_to_real]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hB, inner_sub_sub_eq_measureReal h (hlu i hi) (hlu j hj),
    integral_indicator_const _ (measurableSet_Ioc.inter measurableSet_Ioc), smul_eq_mul, mul_comm]

end Measure

/-- Scalar multiplication, as a bilinear map, multiplies inner products. -/
theorem inner_lsmul_lsmul {𝕜 F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (r r' : 𝕜) (y y' : F) :
    ⟪ContinuousLinearMap.lsmul 𝕜 𝕜 r y, ContinuousLinearMap.lsmul 𝕜 𝕜 r' y'⟫_𝕜 =
      ⟪r, r'⟫_𝕜 * ⟪y, y'⟫_𝕜 := by
  simp only [ContinuousLinearMap.lsmul_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply]
  ring

end TauCeti
