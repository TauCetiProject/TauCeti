/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Factorial quotients in `ℝ≥0∞`

`ENNReal.div_factorial_succ_mul` cancels the last factor of a factorial denominator.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- Multiplying a quotient by `n + 1` cancels the last factor of its factorial denominator. -/
theorem div_factorial_succ_mul (c : ℝ≥0∞) (n : ℕ) :
    c / ((n + 1).factorial : ℝ≥0∞) * (n + 1 : ℝ≥0∞) = c / n.factorial := by
  rw [← ENNReal.mul_div_right_comm, mul_comm c, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one, ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)]

end ENNReal
