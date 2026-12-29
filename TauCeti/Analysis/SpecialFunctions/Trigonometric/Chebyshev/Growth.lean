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
resulting bounds `x^n/2 ≤ T_n((x + x⁻¹)/2)` for `x > 0` and `T_n((x + x⁻¹)/2) ≤ x^n` for `x ≥ 1`.

## Main statements

* `Polynomial.Chebyshev.pow_div_two_le_eval_T_real`: `x^n/2 ≤ T_n((x + x⁻¹)/2)` for `0 < x`.
* `Polynomial.Chebyshev.eval_T_real_le_pow`: `T_n((x + x⁻¹)/2) ≤ x^n` for `1 ≤ x`.
-/

public section

open Real

namespace Polynomial.Chebyshev

/-- At the point `(x + x⁻¹)/2 = cosh (log x)` with `0 < x`, the Chebyshev polynomial `T_n` has
value at least `x^n/2`. -/
theorem pow_div_two_le_eval_T_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ n / 2 ≤ (T ℝ n).eval ((x + x⁻¹) / 2) := by
  rw [← cosh_log hx, T_real_cosh, Int.cast_natCast, ← log_pow, cosh_eq,
    exp_log (pow_pos hx n)]
  linarith [exp_pos (-log (x ^ n))]

/-- At the point `(x + x⁻¹)/2 = cosh (log x)` with `1 ≤ x`, the Chebyshev polynomial `T_n` has
value at most `x^n`. -/
theorem eval_T_real_le_pow (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ n).eval ((x + x⁻¹) / 2) ≤ x ^ n := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  rw [← cosh_log hx₀, T_real_cosh, Int.cast_natCast, ← log_pow, cosh_log (pow_pos hx₀ n)]
  linarith [one_le_pow₀ hx (n := n), inv_le_one_of_one_le₀ (one_le_pow₀ hx (n := n))]

end Polynomial.Chebyshev
