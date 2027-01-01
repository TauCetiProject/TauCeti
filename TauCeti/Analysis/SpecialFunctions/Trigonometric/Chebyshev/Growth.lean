/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.Polynomial.Chebyshev.Eval

/-!
# Growth of the Chebyshev polynomials of the first kind outside `[-1, 1]`

By `Polynomial.Chebyshev.eval_T_add_inv_div_two`, the value at `(x + x⁻¹)/2` is the average
of `x^n` and its reciprocal. For `x > 0` this is at least `x^n/2`. For `x ≥ 1` the reciprocal is
at most `x^n`, so the average is at most `x^n` as well.

## Main statements

* `Polynomial.Chebyshev.pow_div_two_le_eval_T_real`: `x^n/2 ≤ T_n((x + x⁻¹)/2)` for `0 < x`.
* `Polynomial.Chebyshev.eval_T_real_le_pow`: `T_n((x + x⁻¹)/2) ≤ x^n` for `1 ≤ x`.
-/

public section

namespace Polynomial.Chebyshev

/-- At the point `(x + x⁻¹)/2 = cosh (log x)` with `0 < x`, the Chebyshev polynomial `T_n` has
value at least `x^n/2`. -/
theorem pow_div_two_le_eval_T_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ n / 2 ≤ (T ℝ n).eval ((x + x⁻¹) / 2) := by
  rw [eval_T_add_inv_div_two two_ne_zero n hx.ne', zpow_natCast]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) zero_le_two

/-- At the point `(x + x⁻¹)/2 = cosh (log x)` with `1 ≤ x`, the Chebyshev polynomial `T_n` has
value at most `x^n`. -/
theorem eval_T_real_le_pow (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ n).eval ((x + x⁻¹) / 2) ≤ x ^ n := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  rw [eval_T_add_inv_div_two two_ne_zero n hx₀.ne', zpow_natCast]
  linarith [one_le_pow₀ hx (n := n), inv_le_one_of_one_le₀ (one_le_pow₀ hx (n := n))]

end Polynomial.Chebyshev
