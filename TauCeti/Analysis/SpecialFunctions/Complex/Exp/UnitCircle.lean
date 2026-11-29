/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.EqOne

/-!
# Chords and exponential sums on the unit circle

* `TauCeti.norm_exp_ofReal_mul_I_sub_one_of_mem_Icc` removes the absolute value from
  `Complex.norm_exp_I_mul_ofReal_sub_one` for angles in `[0, 2π]`.
* `TauCeti.exp_ofReal_mul_I_ne_one_of_mem_Ioo` excludes `1` for angles in `(0, 2π)` using
  `Complex.eq_zero_of_exp_eq_one_of_norm_lt`.
* `TauCeti.sum_range_exp_mul_I_pow_div` rewrites the harmonic-weighted powers as exponentials
  on `Finset.Icc 1 N`, using `Finset.sum_range_eq_add_Ico` and `Complex.exp_natCast_mul`.
-/

public section

namespace TauCeti

open Complex Finset

open scoped Real

/-- For `0 ≤ θ ≤ 2π`, the chord from `1` to `exp (θ i)` has length `2 sin (θ / 2)`. -/
theorem norm_exp_ofReal_mul_I_sub_one_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * π)) :
    ‖exp (θ * I) - 1‖ = 2 * Real.sin (θ / 2) := by
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [mul_comm _ I, norm_exp_I_mul_ofReal_sub_one, Real.norm_of_nonneg (by positivity)]

/-- For `0 < θ < 2π`, the point `exp (θ i)` is not `1`. -/
theorem exp_ofReal_mul_I_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) :
    exp (θ * I) ≠ 1 := by
  intro hexp
  have hnorm : ‖(θ : ℂ) * I‖ < 2 * π := by
    simpa only [norm_mul, norm_real, Real.norm_of_nonneg hθ.1.le, norm_I, mul_one] using hθ.2
  have him := congrArg im (eq_zero_of_exp_eq_one_of_norm_lt hexp hnorm)
  simp only [mul_I_im, ofReal_re, zero_im] at him
  exact hθ.1.ne' him

/-- For any real angle `θ`, the harmonic-weighted sum of powers of `exp (θ i)` over
`range (N + 1)` equals the sum of `exp (n θ i) / n` over `Icc 1 N`; the term at `0` is zero. -/
theorem sum_range_exp_mul_I_pow_div (θ : ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), exp (θ * I) ^ n / (n : ℂ) =
      ∑ n ∈ Icc 1 N, exp (((n : ℝ) * θ) * I) / (n : ℂ) := by
  rw [sum_range_eq_add_Ico _ N.succ_pos, Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
  simp only [Nat.cast_zero, div_zero, zero_add]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← exp_natCast_mul, ← mul_assoc, ofReal_natCast]

end TauCeti
