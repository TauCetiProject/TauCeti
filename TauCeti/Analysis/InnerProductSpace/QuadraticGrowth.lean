/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Growth of quadratic functions

On a real inner product space the quadratic function `v ↦ a + ⟪b, v⟫ + c ‖v‖²` is at most
`(|a| + ‖b‖ + |c|) (1 + ‖v‖)²` in absolute value
(`TauCeti.abs_add_inner_add_mul_norm_sq_le`).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic function `a + ⟪b, v⟫ + c ‖v‖²` grows at most quadratically: its absolute value is at
most `(|a| + ‖b‖ + |c|) (1 + ‖v‖)²`. -/
theorem abs_add_inner_add_mul_norm_sq_le (a : ℝ) (b : E) (c : ℝ) (v : E) :
    |a + ⟪b, v⟫_ℝ + c * ‖v‖ ^ 2| ≤ (|a| + ‖b‖ + |c|) * (1 + ‖v‖) ^ 2 := by
  have hv := norm_nonneg v
  have h₁ : |a| ≤ |a| * (1 + ‖v‖) ^ 2 := le_mul_of_one_le_right (abs_nonneg a) (by nlinarith)
  have h₂ : |⟪b, v⟫_ℝ| ≤ ‖b‖ * (1 + ‖v‖) ^ 2 := (abs_real_inner_le_norm b v).trans <|
    mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg b)
  have h₃ : |c * ‖v‖ ^ 2| ≤ |c| * (1 + ‖v‖) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c)
  linarith [abs_add_three a ⟪b, v⟫_ℝ (c * ‖v‖ ^ 2)]

end TauCeti
