/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.RingTheory.Polynomial.Chebyshev.Eval

/-!
# Growth of the Chebyshev polynomials of the first kind outside `[-1, 1]`

For `x > 0`, dropping the positive reciprocal term in
`Polynomial.Chebyshev.eval_T_add_inv_div_two` gives a lower bound at `(x + x⁻¹)/2 ≥ 1`.

## Main statements

* `Polynomial.Chebyshev.pow_div_two_le_eval_T_real`: `x^n/2 ≤ T_n((x + x⁻¹)/2)` for `0 < x`.
-/

public section

namespace Polynomial.Chebyshev

/-- At the point `(x + x⁻¹)/2 = cosh (log x)` with `0 < x`, the Chebyshev polynomial `T_n` has
value at least `x^n/2`. -/
theorem pow_div_two_le_eval_T_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ n / 2 ≤ (T ℝ n).eval ((x + x⁻¹) / 2) := by
  rw [eval_T_add_inv_div_two two_ne_zero n hx.ne']
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) zero_le_two

end Polynomial.Chebyshev
