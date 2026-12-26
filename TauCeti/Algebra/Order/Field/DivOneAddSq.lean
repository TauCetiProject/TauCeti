/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for `t / (1 + t ^ 2)`

In a linearly ordered field, the function `σ t = t / (1 + t ^ 2)` takes values in
`[-1 / 2, 1 / 2]` (`TauCeti.abs_div_one_add_sq_le`) and is `1`-Lipschitz
(`TauCeti.abs_div_one_add_sq_sub_le`).
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `t / (1 + t ^ 2)` takes values in `[-1 / 2, 1 / 2]`. -/
theorem abs_div_one_add_sq_le (t : K) : |t / (1 + t ^ 2)| ≤ 1 / 2 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

/-- `t / (1 + t ^ 2)` is `1`-Lipschitz. -/
theorem abs_div_one_add_sq_sub_le (s t : K) :
    |s / (1 + s ^ 2) - t / (1 + t ^ 2)| ≤ |s - t| := by
  have hp : 0 < 1 + s ^ 2 := by positivity
  have hp' : 0 < 1 + t ^ 2 := by positivity
  have e : s / (1 + s ^ 2) - t / (1 + t ^ 2) =
      (s - t) * ((1 - s * t) / ((1 + s ^ 2) * (1 + t ^ 2))) := by
    field_simp
    ring
  rw [e, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_div, abs_of_pos (mul_pos hp hp'), div_le_one (mul_pos hp hp')]
  cases abs_cases (1 - s * t) <;>
    nlinarith [sq_nonneg (s * t), sq_nonneg (s + t), sq_nonneg (s - t)]

end TauCeti
