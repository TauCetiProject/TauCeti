/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

/-!
# Scaling finite sums of real squares

These identities describe the radial and exponential dilations used in hyperbolic coordinates.
-/

public section

namespace Real

variable {ι : Type*} [Fintype ι]

/-- Factor a nonnegative dilation out of the Euclidean length of the vector with head
`r` and tail `r • y`. -/
theorem sqrt_sq_add_sum_smul {r : ℝ} (hr : 0 ≤ r) (y : ι → ℝ) :
    √(r ^ 2 + ∑ i, (r • y) i ^ 2) = r * √(1 + ∑ i, y i ^ 2) := by
  have h : r ^ 2 + ∑ i, (r • y) i ^ 2 = r ^ 2 * (1 + ∑ i, y i ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Scaling by `exp (-s)` twice and compensating by `exp s` leaves one factor of `exp (-s)`. -/
theorem sum_exp_smul_sq_mul_exp (s : ℝ) (v : ι → ℝ) :
    (∑ i, (exp (-s) • v) i ^ 2) * exp s = (∑ i, v i ^ 2) * exp (-s) := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [mul_comm _ (∑ i, v i ^ 2), mul_assoc, sq, mul_assoc, ← exp_add, neg_add_cancel,
    exp_zero, mul_one]

end Real
