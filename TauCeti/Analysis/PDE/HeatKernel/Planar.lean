/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.ChapmanKolmogorov

/-!
# The anisotropic heat kernel on the plane

The kernel at time `t` of the heat equation `∂ₜ = ½ (α ∂₁² + ∂₂²)` on `ℝ × ℝ` is the density of two
independent centred Gaussian variables of variances `α t` and `t`. We define it as the product of
the two densities, for all real `α` and `t`; it vanishes when `α ≤ 0` or `t ≤ 0`.

## Main definitions

* `TauCeti.planarHeatKernel α t z`: the kernel of `∂ₜ = ½ (α ∂₁² + ∂₂²)`.

## Main results

* `TauCeti.planarHeatKernel_eq_inv_mul_exp`: the explicit formula.
* `TauCeti.integral_planarHeatKernel_eq_one`: the kernel has mass `1` for `α, t > 0`, and
  `TauCeti.lintegral_eNorm_planarHeatKernel_le_one`: it has mass at most `1` in general.
* `TauCeti.integral_planarHeatKernel_sub_mul_planarHeatKernel_sub`: the Chapman–Kolmogorov
  identity.
* `TauCeti.integrable_planarHeatKernel_const_sub`: `y ↦ planarHeatKernel α t (x - y)` is integrable
  against every finite measure.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

/-- The anisotropic planar heat kernel, the kernel of `∂ₜ = ½ (α ∂₁² + ∂₂²)`: the density at `z` of
two independent centred Gaussian variables of variances `α t` and `t`. It is `0` for `t ≤ 0`. -/
noncomputable def planarHeatKernel (α t : ℝ) (z : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 (α * t).toNNReal z.1 * gaussianPDFReal 0 t.toNNReal z.2

theorem planarHeatKernel_def (α t : ℝ) (z : ℝ × ℝ) :
    planarHeatKernel α t z =
      gaussianPDFReal 0 (α * t).toNNReal z.1 * gaussianPDFReal 0 t.toNNReal z.2 := (rfl)

/-- The planar heat kernel is nonnegative. -/
theorem planarHeatKernel_nonneg (α t : ℝ) (z : ℝ × ℝ) : 0 ≤ planarHeatKernel α t z := by
  rw [planarHeatKernel_def]
  exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

/-- For `α > 0` the planar heat kernel is positive at times `t > 0`. -/
theorem planarHeatKernel_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (z : ℝ × ℝ) :
    0 < planarHeatKernel α t z := by
  rw [planarHeatKernel_def]
  exact mul_pos (gaussianPDFReal_pos _ _ _ (toNNReal_pos.2 (mul_pos hα ht)).ne')
    (gaussianPDFReal_pos _ _ _ (toNNReal_pos.2 ht).ne')

/-- The planar heat kernel is even. -/
@[simp]
theorem planarHeatKernel_neg (α t : ℝ) (z : ℝ × ℝ) :
    planarHeatKernel α t (-z) = planarHeatKernel α t z := by
  simp only [planarHeatKernel_def, Prod.fst_neg, Prod.snd_neg, Probability.gaussianPDFReal_zero_neg]

/-- The planar heat kernel vanishes at times `t ≤ 0`. -/
theorem planarHeatKernel_eq_zero_of_time_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) (z : ℝ × ℝ) :
    planarHeatKernel α t z = 0 := by
  simp [planarHeatKernel_def, toNNReal_of_nonpos ht]

/-- For `α ≤ 0` the variances `α t` and `t` are not both positive, and the kernel vanishes. -/
theorem planarHeatKernel_eq_zero_of_coeff_nonpos {α : ℝ} (hα : α ≤ 0) (t : ℝ) (z : ℝ × ℝ) :
    planarHeatKernel α t z = 0 := by
  rcases le_total 0 t with ht | ht
  · simp [planarHeatKernel_def, toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hα ht)]
  · exact planarHeatKernel_eq_zero_of_time_nonpos α ht z

/-- The formula `(2 π t √α)⁻¹ exp (-z₁² / (2 α t) - z₂² / (2 t))` for the planar heat kernel. For
`α ≤ 0` both sides are `0`. -/
theorem planarHeatKernel_eq_inv_mul_exp (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    planarHeatKernel α t z =
      (2 * π * t * √α)⁻¹ * exp (-z.1 ^ 2 / (2 * α * t) - z.2 ^ 2 / (2 * t)) := by
  rcases le_or_gt α 0 with hα | hα
  · simp [planarHeatKernel_eq_zero_of_coeff_nonpos hα, sqrt_eq_zero_of_nonpos hα]
  have hsqrt : √(2 * π * (α * t)) * √(2 * π * t) = 2 * π * t * √α := by
    rw [← sqrt_mul (by positivity),
      show 2 * π * (α * t) * (2 * π * t) = (2 * π * t) ^ 2 * α by ring, sqrt_sq_mul,
      abs_of_nonneg (by positivity)]
  simp only [planarHeatKernel_def, gaussianPDFReal, coe_toNNReal _ ht,
    coe_toNNReal _ (mul_nonneg hα.le ht), sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, hsqrt, ← exp_add]
  congr 2
  ring

/-- The planar heat kernel is jointly measurable in time and space. -/
theorem measurable_uncurry_planarHeatKernel (α : ℝ) :
    Measurable (Function.uncurry (planarHeatKernel α)) := by
  have h := Probability.measurable_uncurry_gaussianPDFReal_toNNReal 0
  simp only [Function.uncurry_def, planarHeatKernel_def]
  exact (h.comp (f := fun a : ℝ × ℝ × ℝ ↦ (α * a.1, a.2.1)) (by fun_prop)).mul
    (h.comp (f := fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.2)) (by fun_prop))

/-- The planar heat kernel has mass at most `1`. -/
theorem lintegral_eNorm_planarHeatKernel_le_one (α t : ℝ) :
    ∫⁻ z, ‖planarHeatKernel α t z‖ₑ ≤ 1 := by
  have hm (v : ℝ≥0) : Measurable fun x ↦ ‖gaussianPDFReal 0 v x‖ₑ :=
    (measurable_gaussianPDFReal 0 v).eNorm
  simp only [planarHeatKernel_def, eNorm_mul]
  rw [Measure.volume_eq_prod, lintegral_prod_mul (hm _).aemeasurable (hm _).aemeasurable]
  exact mul_le_one (Probability.lintegral_eNorm_gaussianPDFReal_le_one _ _)
    (Probability.lintegral_eNorm_gaussianPDFReal_le_one _ _)

/-- For `α > 0` the planar heat kernel at a time `t > 0` has mass `1`. -/
theorem integral_planarHeatKernel_eq_one {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ z, planarHeatKernel α t z = 1 := by
  simp only [planarHeatKernel_def]
  rw [Measure.volume_eq_prod, integral_prod_mul,
    integral_gaussianPDFReal_eq_one 0 (toNNReal_pos.2 (mul_pos hα ht)).ne',
    integral_gaussianPDFReal_eq_one 0 (toNNReal_pos.2 ht).ne', mul_one]

/-- **The Chapman–Kolmogorov identity** for the planar heat kernel, at times `s, t > 0`. For `α ≤ 0`
both sides are `0`. -/
theorem integral_planarHeatKernel_sub_mul_planarHeatKernel_sub (α : ℝ) {s t : ℝ} (ht : 0 < t)
    (hs : 0 < s) (x w : ℝ × ℝ) :
    ∫ y, planarHeatKernel α t (x - y) * planarHeatKernel α s (y - w) =
      planarHeatKernel α (t + s) (x - w) := by
  rcases le_or_gt α 0 with hα | hα
  · simp [planarHeatKernel_eq_zero_of_coeff_nonpos hα]
  have hv {c r : ℝ} (hc : 0 < c) (hr : 0 < r) : (c * r).toNNReal ≠ 0 :=
    (toNNReal_pos.2 (mul_pos hc hr)).ne'
  have h (y : ℝ × ℝ) : planarHeatKernel α t (x - y) * planarHeatKernel α s (y - w) =
      (gaussianPDFReal 0 (α * t).toNNReal (x.1 - y.1) *
          gaussianPDFReal 0 (α * s).toNNReal (y.1 - w.1)) *
        (gaussianPDFReal 0 t.toNNReal (x.2 - y.2) * gaussianPDFReal 0 s.toNNReal (y.2 - w.2)) := by
    simp only [planarHeatKernel_def, Prod.fst_sub, Prod.snd_sub]
    ring
  simp only [h]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun a ↦ gaussianPDFReal 0 (α * t).toNNReal (x.1 - a) *
        gaussianPDFReal 0 (α * s).toNNReal (a - w.1))
      fun a ↦ gaussianPDFReal 0 t.toNNReal (x.2 - a) * gaussianPDFReal 0 s.toNNReal (a - w.2),
    Probability.integral_gaussianPDFReal_sub_mul_gaussianPDFReal_sub _ _ _ _ (hv hα ht) (hv hα hs),
    Probability.integral_gaussianPDFReal_sub_mul_gaussianPDFReal_sub _ _ _ _
      (toNNReal_pos.2 ht).ne' (toNNReal_pos.2 hs).ne',
    ← toNNReal_add (mul_pos hα ht).le (mul_pos hα hs).le, ← toNNReal_add ht.le hs.le, ← mul_add,
    planarHeatKernel_def, Prod.fst_sub, Prod.snd_sub, add_zero]

/-- Against a finite measure the planar heat kernel is integrable. -/
theorem integrable_planarHeatKernel_const_sub (ς : Measure (ℝ × ℝ)) [IsFiniteMeasure ς] (α t : ℝ)
    (x : ℝ × ℝ) : Integrable (fun y ↦ planarHeatKernel α t (x - y)) ς := by
  refine .of_bound ((measurable_uncurry_planarHeatKernel α).comp (f := fun y ↦ (t, x - y))
    (by fun_prop)).aestronglyMeasurable
      ((√(2 * π * (α * t).toNNReal))⁻¹ * (√(2 * π * t.toNNReal))⁻¹) (.of_forall fun y ↦ ?_)
  simp only [planarHeatKernel_def, norm_mul, norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact mul_le_mul (Probability.gaussianPDFReal_le _ _ _) (Probability.gaussianPDFReal_le _ _ _)
    (gaussianPDFReal_nonneg _ _ _) (by positivity)

end TauCeti
