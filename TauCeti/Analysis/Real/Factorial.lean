/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Comparison of powers of `π` with factorials

`Real.pi_pow_le_factorial_of_eq_zero_or_seven_le` establishes `π ^ n ≤ n!` at `n = 0`
and for `n ≥ 7`. The inequality fails for `1 ≤ n ≤ 6`. Where it holds, the factor
`(π ^ k / k!) ^ m` in the affine Hua integral bound is at most one and can be dropped.
-/

public section

namespace Real

/-- The power `π ^ n` is bounded by `n!` when `n` is zero or at least seven. -/
theorem pi_pow_le_factorial_of_eq_zero_or_seven_le {n : ℕ} (hn : n = 0 ∨ 7 ≤ n) :
    π ^ n ≤ (n.factorial : ℝ) := by
  rcases hn with rfl | hn
  · simp
  induction n, hn using Nat.le_induction with
  | base =>
    exact (pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 7).trans (by norm_num [Nat.factorial])
  | succ n hn ih =>
    have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hπ : π ≤ (n : ℝ) + 1 := by linarith [pi_lt_d2]
    calc
      π ^ (n + 1) = π ^ n * π := pow_succ _ _
      _ ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) := mul_le_mul ih hπ pi_pos.le (by positivity)
      _ = ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]

end Real
