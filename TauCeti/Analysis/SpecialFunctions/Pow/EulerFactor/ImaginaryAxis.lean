/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Imaginary zeros of an Euler factor

For a positive real base `q ≠ 1`, the factor `1 - q^(-it)` vanishes at the integer multiples
of `2π / log q`. For `q = 0` the same formula gives only `t = 0` by total division.
-/

public section

namespace Complex

/-- The ordinates of the zeros of a single unweighted Euler factor on the imaginary axis. -/
theorem one_sub_ofReal_cpow_neg_ofReal_mul_I_eq_zero_iff {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≠ 1)
    {t : ℝ} : 1 - (q : ℂ) ^ (-(t * I)) = 0 ↔ ∃ k : ℤ, t = 2 * Real.pi * k / Real.log q := by
  rw [sub_eq_zero, eq_comm]
  rcases hq.eq_or_lt with rfl | hpos
  · simp [zero_cpow_eq_iff]
  rw [cpow_neg, inv_eq_one, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne')]
  rw [← ofReal_log hpos.le, exp_eq_one_iff]
  refine exists_congr fun k ↦ ?_
  rw [eq_div_iff (Real.log_ne_zero_of_pos_of_ne_one hpos hq₁)]
  constructor
  · intro h
    have hi := congrArg im h
    simp [← mul_assoc] at hi
    linear_combination hi
  · intro h
    have hc := congrArg ofReal h
    simp only [ofReal_mul, ofReal_ofNat, ofReal_intCast] at hc
    linear_combination I * hc

end Complex
