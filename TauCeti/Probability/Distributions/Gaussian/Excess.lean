/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Exponential bounds for Gaussian excesses

For a standard real Gaussian variable `g` and a threshold `t ≥ 0`, the quadratic moment of
`max (|g| - t) 0` is at most `exp (-t² / 2)`. Consequently its `L²` norm is at most
`exp (-t² / 4)`. This is the scalar estimate used when splitting Gaussian coefficients into
a bounded part and an excess in comparisons of Gaussian and unit random sums.

The identity `gaussianReal_map_abs` identifies the modulus law with the half-normal law.
The estimate follows by translating its density on the positive half-line:
`exp (-(x + t)² / 2) ≤ exp (-t² / 2) * exp (-x² / 2)` for `x, t ≥ 0`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 71–73.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

/-- The quadratic moment of the excess of a standard real Gaussian modulus above a
nonnegative threshold decays exponentially, with no prefactor. -/
theorem lintegral_sq_excess_gaussianReal_le {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (max (|x| - t) 0 ^ 2) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (exp (-t ^ 2 / 2)) := by
  have hsq : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂chiMeasure 1 1 = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pow_chiMeasure 1 1 2)
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg x), integral_sq_chiMeasure
      (by norm_num : (0 : ℝ) ≤ 1) zero_lt_one]
    norm_num
  rw [chiMeasure_eq_withDensity zero_lt_one,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_chiPDF _ _) (by fun_prop)] at hsq
  dsimp only [Pi.mul_apply] at hsq
  calc
    _ = ∫⁻ x, ENNReal.ofReal (max (x - t) 0 ^ 2) ∂chiMeasure 1 1 := by
      have hfold : (gaussianReal 0 1).map abs = chiMeasure 1 1 := by
        simpa only [NNReal.coe_one, sqrt_one] using gaussianReal_map_abs (v := 1) one_ne_zero
      rw [← hfold, lintegral_map (by fun_prop) (by fun_prop)]
    _ = ∫⁻ x, chiPDF 1 1 (x + t) * ENNReal.ofReal (max x 0 ^ 2) := by
      rw [chiMeasure_eq_withDensity zero_lt_one,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_chiPDF _ _) (by fun_prop),
        ← lintegral_add_right_eq_self _ t]
      simp only [Pi.mul_apply, add_sub_cancel_right]
    _ ≤ ∫⁻ x, ENNReal.ofReal (exp (-t ^ 2 / 2)) *
        (chiPDF 1 1 x * ENNReal.ofReal (x ^ 2)) := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : 0 < x
      · have hxt : 0 < x + t := by linarith
        rw [max_eq_left hx.le]
        have hd : chiPDF 1 1 (x + t) ≤ ENNReal.ofReal (exp (-t ^ 2 / 2)) * chiPDF 1 1 x := by
          rw [chiPDF_of_pos zero_lt_one zero_lt_one hxt,
            chiPDF_of_pos zero_lt_one zero_lt_one hx, ← ENNReal.ofReal_mul (exp_nonneg _)]
          simp only [div_one, sub_self, rpow_zero, mul_one]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_left_comm]
          gcongr
          rw [← exp_add]
          apply exp_le_exp.mpr
          nlinarith
        exact (mul_le_mul' hd le_rfl).trans_eq (mul_assoc _ _ _)
      · simp [max_eq_right (le_of_not_gt hx)]
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), hsq, mul_one]

/-- The `L²` norm of the excess of a standard real Gaussian modulus above a nonnegative
threshold is at most `exp (-t² / 4)`. -/
theorem eLpNorm_excess_gaussianReal_two_le {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun x : ℝ ↦ max (|x| - t) 0) 2 (gaussianReal 0 1) ≤
      ENNReal.ofReal (exp (-t ^ 2 / 4)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (by fun_prop)]
  simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal (le_max_right _ _),
    ENNReal.rpow_two, ← ENNReal.ofReal_pow (le_max_right _ _)]
  calc
    _ ≤ ENNReal.ofReal (exp (-t ^ 2 / 2)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_sq_excess_gaussianReal_le ht) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (exp_nonneg _) (by positivity), ← exp_mul]
      congr 2
      ring

end TauCeti.Probability
