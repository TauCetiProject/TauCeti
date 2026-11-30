/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt

/-!
# A logarithmic Cauchy–Schwarz inequality

The logarithmic kernel of a product in the unit interval is bounded by the geometric mean of
the logarithmic kernels of the two squares. Applied to the modulus of a complex product, this
controls the logarithmic denominator in a fractional linear composition.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §5.
-/

public section

open Filter Finset
open scoped Topology

namespace Real

/-- Cauchy–Schwarz for the power series of the logarithm at one. -/
theorem neg_log_one_sub_mul_le_sqrt_mul_sqrt {a b : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b) (hb₁ : b < 1) :
    -log (1 - a * b) ≤ √(-log (1 - a ^ 2)) * √(-log (1 - b ^ 2)) := by
  have hab : a * b < 1 := by nlinarith
  have haa : a ^ 2 < 1 := by nlinarith
  have hbb : b ^ 2 < 1 := by nlinarith
  have hseries {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :=
    (hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx).trans_lt hx₁)).tendsto_sum_nat
  have hl := hseries (mul_nonneg ha hb) hab
  have hr := ((continuous_sqrt.continuousAt.tendsto.comp (hseries (sq_nonneg a) haa)).mul
    (continuous_sqrt.continuousAt.tendsto.comp (hseries (sq_nonneg b) hbb)))
  refine le_of_tendsto_of_tendsto' hl hr fun n ↦ ?_
  have hterm (i : ℕ) :
      (a * b) ^ (i + 1) / (i + 1 : ℝ) =
        √((a ^ 2) ^ (i + 1) / (i + 1 : ℝ)) * √((b ^ 2) ^ (i + 1) / (i + 1 : ℝ)) := by
    rw [← sqrt_mul (by positivity)]
    have heq :
        ((a ^ 2) ^ (i + 1) / (i + 1 : ℝ)) * ((b ^ 2) ^ (i + 1) / (i + 1 : ℝ)) =
          ((a * b) ^ (i + 1) / (i + 1 : ℝ)) ^ 2 := by
      rw [div_mul_div_comm, ← mul_pow, div_pow, ← pow_mul, Nat.mul_comm (i + 1) 2, pow_mul]
      rw [pow_two (i + 1 : ℝ), mul_pow a b 2]
    rw [heq, sqrt_sq (by positivity)]
  simp_rw [hterm]
  exact sum_sqrt_mul_sqrt_le _ (fun _ ↦ by positivity) (fun _ ↦ by positivity)

end Real

namespace Complex

/-- The absolute logarithm of the modulus of one plus a point in the unit disc. -/
theorem abs_log_norm_one_add_le_neg_log_one_sub_norm {w : ℂ} (hw : ‖w‖ < 1) :
    |Real.log ‖1 + w‖| ≤ -Real.log (1 - ‖w‖) := by
  have hlo : 1 - ‖w‖ ≤ ‖1 + w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-w)
    simpa only [norm_one, norm_neg, sub_neg_eq_add] using h
  have hhi : ‖1 + w‖ ≤ (1 - ‖w‖)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, ← one_div, le_div_iff₀ (sub_pos.mpr hw)]
    nlinarith [sq_nonneg ‖w‖]
  have hpos := (sub_pos.mpr hw).trans_le hlo
  rw [abs_le]
  constructor
  · rw [neg_neg]
    exact Real.log_le_log (sub_pos.mpr hw) hlo
  · rw [← Real.log_inv]
    exact Real.log_le_log hpos hhi

/-- The logarithmic denominator for a product of two points in the open unit disc is bounded
by the geometric mean of their two logarithmic defects. -/
theorem abs_log_norm_one_add_mul_le_sqrt_mul_sqrt {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    |Real.log ‖1 + a * b‖| ≤
      √(-Real.log (1 - ‖a‖ ^ 2)) * √(-Real.log (1 - ‖b‖ ^ 2)) := by
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg a, norm_nonneg b]
  refine (abs_log_norm_one_add_le_neg_log_one_sub_norm hab).trans ?_
  rw [norm_mul]
  exact Real.neg_log_one_sub_mul_le_sqrt_mul_sqrt (norm_nonneg a) ha (norm_nonneg b) hb

end Complex
