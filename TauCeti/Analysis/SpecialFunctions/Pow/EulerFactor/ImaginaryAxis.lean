/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Imaginary zeros of an Euler factor

For a natural base `p > 1`, the factor `1 - p^(-it)` vanishes at integer multiples of
`2π / log p`. For `p = 0` the same formula gives only `t = 0` by total division.
-/

public section

namespace Complex

/-- The ordinates of the zeros of a single unweighted Euler factor on the imaginary axis. -/
theorem one_sub_natCast_cpow_neg_ofReal_mul_I_eq_zero_iff {p : ℕ} (hp : p ≠ 1) {t : ℝ} :
    1 - (p : ℂ) ^ (-(t * I)) = 0 ↔ ∃ k : ℤ, t = 2 * Real.pi * k / Real.log p := by
  rw [sub_eq_zero, eq_comm]
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp [zero_cpow_eq_iff]
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  rw [cpow_neg, inv_eq_one, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp₀)]
  rw [← natCast_log, exp_eq_one_iff]
  refine exists_congr fun k ↦ ?_
  rw [eq_div_iff (Real.log_pos hp₁).ne']
  constructor
  · intro h
    have hi := congrArg im h
    simp [← mul_assoc, -natCast_log] at hi
    linear_combination hi
  · intro h
    have hc := congrArg ofReal h
    simp only [ofReal_mul, ofReal_ofNat, ofReal_intCast] at hc
    linear_combination I * hc

end Complex
