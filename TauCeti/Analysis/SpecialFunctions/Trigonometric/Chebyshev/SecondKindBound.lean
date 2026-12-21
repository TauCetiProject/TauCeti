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
`|U_n x| ≤ |n + 1|`, for every integer index `n`. It follows from `U_{n+1} = X U_n + T_{n+1}` by
induction, and it is attained at `x = 1`, where `U_n 1 = n + 1`.

## Main statements

* `Polynomial.Chebyshev.abs_eval_U_real_le`: `|U_n x| ≤ |n + 1|` for `|x| ≤ 1`.
-/

public section

namespace Polynomial.Chebyshev

/-- On `[-1, 1]` the Chebyshev polynomial `U_n` of the second kind is at most `|n + 1|` in absolute
value. -/
theorem abs_eval_U_real_le (n : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |(U ℝ n).eval x| ≤ |(n : ℝ) + 1| := by
  have key (m : ℕ) : |(U ℝ m).eval x| ≤ m + 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hT := abs_eval_T_real_le_one (m + 1) hx
      have hU : |x * (U ℝ m).eval x| ≤ m + 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih
      push_cast
      rw [U_eq_X_mul_U_add_T, eval_add, eval_mul, eval_X]
      linarith [abs_add_le (x * (U ℝ m).eval x) ((T ℝ (m + 1)).eval x)]
  -- Negative indices reduce to nonnegative ones by `U_{-n-2} = -U_n` and `U_{-1} = 0`.
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact (key m).trans (le_abs_self _)
  · cases m with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ m =>
        have h : (-((m + 1 + 1 : ℕ) : ℤ)) = -(m : ℤ) - 2 := by push_cast; ring
        rw [h, U_neg_sub_two, eval_neg, abs_neg]
        refine (key m).trans ((le_abs_self _).trans_eq ?_)
        rw [← abs_neg ((m : ℝ) + 1)]
        congr 1
        push_cast
        ring

end Polynomial.Chebyshev
