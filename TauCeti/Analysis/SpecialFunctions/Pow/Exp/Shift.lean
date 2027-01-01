/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Exponential bounds for shifted powers

The shift contributes a constant factor independent of the integration variable.
-/

public section

/-- Bound a nonnegative power of a shifted base by an exponential of any positive rate. -/
theorem Real.add_rpow_le_mul_exp {p b t a : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (ht : 0 ≤ t + a) :
    (t + a) ^ p ≤ (p / b) ^ p * Real.exp (a * b) * Real.exp (b * t) := by
  have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs (t + a) hp hb.ne'
  rw [abs_of_pos hb, abs_of_nonneg ht, mul_add, add_comm (b * t), Real.exp_add,
    ← mul_assoc, mul_comm b a] at h
  exact h
