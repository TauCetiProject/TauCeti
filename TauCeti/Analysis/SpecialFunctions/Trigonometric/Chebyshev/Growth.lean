/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Growth of the Chebyshev polynomials of the first kind outside `[-1, 1]`

Every real `μ ≥ 1` is `(x + x⁻¹)/2 = cosh (log x)` for some `x ≥ 1`, and Mathlib's
`Polynomial.Chebyshev.T_real_cosh` gives `T_n(cosh y) = cosh (n y)`. This file records the
resulting lower bound `x^n/2 ≤ T_n((x + x⁻¹)/2)` for every real `x > 0`.

## Main statements

* `Polynomial.Chebyshev.eval_T_real_add_inv_div_two`: for `x ≠ 0`,
  `T_n((x + x⁻¹)/2) = (x^n + (x^n)⁻¹)/2`.
* `Polynomial.Chebyshev.pow_div_two_le_eval_T_real`: `x^n/2 ≤ T_n((x + x⁻¹)/2)` for `0 < x`.
-/

public section

open Real

namespace Polynomial.Chebyshev

/-- For a nonzero real `x`, the Chebyshev polynomial `T_n` sends the average of `x`
and its reciprocal to the average of `x^n` and its reciprocal. -/
theorem eval_T_real_add_inv_div_two (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (T ℝ n).eval ((x + x⁻¹) / 2) = (x ^ n + (x ^ n)⁻¹) / 2 := by
  have hp {y : ℝ} (hy : 0 < y) :
      (T ℝ n).eval ((y + y⁻¹) / 2) = (y ^ n + (y ^ n)⁻¹) / 2 := by
    rw [← cosh_log hy, T_real_cosh, Int.cast_natCast, ← log_pow, cosh_log (pow_pos hy n)]
  rcases hx.lt_or_gt with hx | hx
  · obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = -y := ⟨-x, neg_pos.mpr hx, (neg_neg x).symm⟩
    rw [inv_neg, ← neg_add, neg_div, T_eval_neg, Int.cast_negOnePow_natCast, hp hy,
      ← inv_pow, ← inv_pow, inv_neg, neg_pow, neg_pow]
    ring
  · exact hp hx

/-- At the point `(x + x⁻¹)/2 = cosh (log x)` with `0 < x`, the Chebyshev polynomial `T_n` has
value at least `x^n/2`. -/
theorem pow_div_two_le_eval_T_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ n / 2 ≤ (T ℝ n).eval ((x + x⁻¹) / 2) := by
  rw [eval_T_real_add_inv_div_two n hx.ne']
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) zero_le_two

end Polynomial.Chebyshev
