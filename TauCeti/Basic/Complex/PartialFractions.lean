/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Partial fractions with denominator `a² + t²`

Over `ℂ` the sum of two squares factors as `a² + t² = (t + ia)(t − ia)`, which gives the partial
fractions of `t e/(a² + t²)`.

## Main results

* `Complex.sq_add_sq_eq_mul`: `a² + t² = (t + ia)(t − ia)`.
* `Complex.mul_div_sq_add_sq_eq`: `t e/(a² + t²) = (e/(t + ia) + e/(t − ia))/2`.
-/

public section

namespace Complex

/-- `a² + t² = (t + ia)(t − ia)`. -/
theorem sq_add_sq_eq_mul (a t : ℂ) : a ^ 2 + t ^ 2 = (t + a * I) * (t - a * I) := by
  linear_combination a ^ 2 * I_sq

/-- The partial fractions `t e/(a² + t²) = (e/(t + ia) + e/(t − ia))/2`. -/
theorem mul_div_sq_add_sq_eq {a t : ℂ} (h : a ^ 2 + t ^ 2 ≠ 0) (e : ℂ) :
    t * e / (a ^ 2 + t ^ 2) = (e / (t + a * I) + e / (t - a * I)) / 2 := by
  rw [sq_add_sq_eq_mul] at h ⊢
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  field_simp
  ring

end Complex
