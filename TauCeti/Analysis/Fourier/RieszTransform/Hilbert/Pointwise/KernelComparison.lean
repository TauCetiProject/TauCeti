/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential

/-!
# Comparison of the Hilbert kernel at two nearby points

The kernel of the Hilbert transform on the line is `1 / (π (x - z))`. If `|y - x| ≤ r / 3`, the
kernels at `x` and at `y` differ, at every `z` with `|x - z| ≥ r`, by at most the Cauchy density
`r / (π ((z - x)² + r²))` of location `x` and scale `r`. That density is radially decreasing about
`x` with integral `1`, so the difference of the two kernels, integrated against `‖g‖` over the
points at distance more than `r` from `x`, is at most the Hardy–Littlewood maximal function of `g`
at `x`.

The constant `1 / 3` is the largest possible: for `z = x + r` and `y = x + c r` with `0 < c < 1`
the pointwise estimate reads `c / (1 - c) ≤ 1 / 2`.

## Main results

* `TauCeti.enorm_inv_pi_mul_sub_inv_pi_mul_le_cauchyPDF`: the pointwise estimate.
* `TauCeti.setLIntegral_enorm_inv_pi_mul_sub_inv_pi_mul_smul_le_maximalFunction`: the integrated
  estimate.

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, §5.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- For `|y - x| ≤ r / 3` and `r ≤ |x - z|`, the Hilbert kernels at `x` and at `y` differ at `z` by
at most the Cauchy density of location `x` and scale `r`. -/
theorem enorm_inv_pi_mul_sub_inv_pi_mul_le_cauchyPDF {r : ℝ≥0} {x y z : ℝ}
    (hy : |y - x| ≤ r / 3) (hz : r ≤ |x - z|) :
    ‖(Real.pi * (x - z))⁻¹ - (Real.pi * (y - z))⁻¹‖ₑ ≤ cauchyPDF x r z := by
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain rfl : y = x := by simpa [sub_eq_zero] using hy
    simp
  have hr : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr0)
  have hyz : 2 / 3 * |x - z| ≤ |y - z| := by
    linarith [abs_sub_le x y z, abs_sub_comm x y]
  have hx0 : 0 < |x - z| := hr.trans_le hz
  have hy0 : 0 < |y - z| := by linarith
  have key : |y - x| / (|x - z| * |y - z|) ≤ r * (|x - z| ^ 2 + (r : ℝ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |x - z| ^ 2 + (r : ℝ) ^ 2 ≤ 2 * |x - z| ^ 2 := by nlinarith
    calc |y - x| * (|x - z| ^ 2 + (r : ℝ) ^ 2) ≤ r / 3 * (2 * |x - z| ^ 2) := by gcongr
      _ = r * (|x - z| * (2 / 3 * |x - z|)) := by ring
      _ ≤ r * (|x - z| * |y - z|) := by gcongr
  have heq : (Real.pi * (x - z))⁻¹ - (Real.pi * (y - z))⁻¹ =
      Real.pi⁻¹ * ((y - x) / ((x - z) * (y - z))) := by
    field [abs_pos.1 hx0, abs_pos.1 hy0]
  have hsq : (z - x) ^ 2 = |x - z| ^ 2 := by rw [sq_abs, sub_sq_comm]
  rw [← ofReal_norm, heq]
  simp only [norm_mul, norm_div, Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le),
    Real.norm_eq_abs, cauchyPDF_def, cauchyPDFReal_def, hsq, mul_assoc]
  gcongr

/-- For `|y - x| ≤ r / 3`, the integral of `‖g‖` against the difference of the Hilbert kernels at
`x` and at `y`, over the points at distance more than `r` from `x`, is at most the maximal function
of `g` at `x`. No measurability of `g` is needed. -/
theorem setLIntegral_enorm_inv_pi_mul_sub_inv_pi_mul_smul_le_maximalFunction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) {r x y : ℝ} (hy : |y - x| ≤ r / 3) :
    ∫⁻ z in {z | r < |x - z|}, ‖((Real.pi * (x - z))⁻¹ - (Real.pi * (y - z))⁻¹) • g z‖ₑ ≤
      maximalFunction volume g x := by
  lift r to ℝ≥0 using by linarith [abs_nonneg (y - x)]
  have hlt : ∀ᵐ z, cauchyPDF x r z < ∞ := .of_forall fun z ↦ by simp [cauchyPDF_def]
  -- A measurable minorant of `‖g‖` with the same integral against the Cauchy density.
  obtain ⟨φ, hφ, hφg, hint⟩ := exists_measurable_le_lintegral_eq
    (volume.withDensity (cauchyPDF x r)) fun z ↦ ‖g z‖ₑ
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_cauchyPDF x r) hlt,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_cauchyPDF x r) hlt] at hint
  have hpoisson := upperHalfPlanePoissonLIntegral_withDensity_le_maximalFunction φ
    (x + (r : ℝ) * Complex.I)
  rw [upperHalfPlanePoissonLIntegral_withDensity hφ.eNorm.aemeasurable] at hpoisson
  calc _ ≤ ∫⁻ z in {z | (r : ℝ) < |x - z|}, cauchyPDF x r z * ‖g z‖ₑ := by
        refine setLIntegral_mono' (measurableSet_lt measurable_const (by fun_prop)) fun z hz ↦ ?_
        rw [eNorm_smul]
        gcongr
        exact enorm_inv_pi_mul_sub_inv_pi_mul_le_cauchyPDF hy (le_of_lt hz)
    _ ≤ ∫⁻ z, cauchyPDF x r z * ‖g z‖ₑ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, cauchyPDF x r z * φ z := hint
    _ ≤ maximalFunction volume φ x := by
        simpa [upperHalfPlanePoissonKernel_eq_cauchyPDFReal, cauchyPDF_def, mul_comm]
          using hpoisson
    _ ≤ _ := maximalFunction_mono_ae (.of_forall fun z ↦ by simpa using hφg z)

end TauCeti
