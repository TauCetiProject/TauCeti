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

* `Polynomial.Chebyshev.pow_div_two_le_eval_T_real`: `x^n/2 ≤ T_n((x + x⁻¹)/2)` for `0 < x`.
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

end Polynomial.Chebyshev
