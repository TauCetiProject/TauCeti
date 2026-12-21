/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The Chebyshev polynomials of the second kind on `[-1, 1]`

Mathlib proves `|T_n x| ≤ 1` for `|x| ≤ 1`. The corresponding bound for the second kind is
`|U_n x| ≤ |n + 1|`, for every integer index `n`. Since `T_{n+1}' = (n + 1) U_n`, it follows from
Mathlib's bound `|T_{n+1}'(x)| ≤ T_{n+1}'(1) = (n + 1)²` on `[-1, 1]`, and it is attained at
`x = 1`, where `U_n 1 = n + 1`.

## Main statements

* `Polynomial.Chebyshev.abs_eval_U_real_le`: `|U_n x| ≤ |n + 1|` for `|x| ≤ 1`.
-/

public section

namespace Polynomial.Chebyshev

/-- On `[-1, 1]` the Chebyshev polynomial `U_n` of the second kind is at most `|n + 1|` in absolute
value. -/
theorem abs_eval_U_real_le (n : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |(U ℝ n).eval x| ≤ |(n : ℝ) + 1| := by
  -- `T_{n+1}' = (n + 1) U_n`, so Mathlib's bound `|T_{n+1}'(x)| ≤ T_{n+1}'(1) = (n + 1)²`
  -- gives the claim after cancelling `|n + 1|`; the case `n = -1` is `U_{-1} = 0`.
  rcases eq_or_ne ((n : ℝ) + 1) 0 with h | h
  · obtain rfl : n = -1 := by exact_mod_cast eq_neg_of_add_eq_zero_left h
    simp
  have hd := abs_iterate_derivative_T_real_le (n + 1) 1 hx
  rw [Function.iterate_one, derivative_T_eval_one, T_derivative_eq_U, add_sub_cancel_right,
    eval_mul, eval_intCast, abs_mul, sq, ← abs_mul_self, abs_mul] at hd
  push_cast at hd
  exact le_of_mul_le_mul_left hd (abs_pos.2 h)

end Polynomial.Chebyshev
