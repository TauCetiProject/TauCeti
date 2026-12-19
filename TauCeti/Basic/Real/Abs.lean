/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Inequalities for real absolute values

Standalone inequalities involving the real absolute value.

## Main results

* `Real.sq_mul_abs_add_mul_abs_le`: `(a |a| + b |b|)² ≤ (a + b)² (|a| + |b|)²`.
-/

public section

namespace Real

/-- For any two real numbers `a` and `b`,
`(a |a| + b |b|)² ≤ (a + b)² (|a| + |b|)²`, with equality when `a` and `b` have opposite signs. -/
theorem sq_mul_abs_add_mul_abs_le (a b : ℝ) :
    (a * |a| + b * |b|) ^ 2 ≤ (a + b) ^ 2 * (|a| + |b|) ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg a)
      (sq_nonneg b))]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb, mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos ha hb) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

end Real
