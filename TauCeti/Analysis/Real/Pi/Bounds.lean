/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Order.Field.Basic

/-!
# Inequalities involving `π`

`Real.pi_pow_le_factorial_iff` characterizes `π ^ n ≤ n!`: it holds exactly at `n = 0`
and for `n ≥ 7`. `Real.abs_mul_two_pi_le_mul_pi_iff` compares `|t * (2 * π)|` with a multiple of
`π`. `Real.ne_intCast_mul_pi_of_mem_Ioo_neg_pi_zero` says that no element of `(-π, 0)` is an integer
multiple of `π`, and `Real.div_two_mem_Ioo_neg_pi_zero` that halving maps `(-2π, 0)` into this
interval. This module extends `Mathlib.Analysis.Real.Pi.Bounds`.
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

/-- When `n` is zero or at least seven, every natural power of `π ^ n / n!` is at most one. -/
theorem pi_pow_div_factorial_pow_le_one_of_eq_zero_or_seven_le {n : ℕ}
    (hn : n = 0 ∨ 7 ≤ n) (m : ℕ) : (π ^ n / (n.factorial : ℝ)) ^ m ≤ 1 := by
  have h := (div_le_one (by positivity : 0 < (n.factorial : ℝ))).2
    (pi_pow_le_factorial_of_eq_zero_or_seven_le hn)
  exact pow_le_one₀ (by positivity) h

/-- The factorial dominates the corresponding power of `π` exactly at zero and from seven on. -/
theorem pi_pow_le_factorial_iff {n : ℕ} : π ^ n ≤ (n.factorial : ℝ) ↔ n = 0 ∨ 7 ≤ n := by
  refine ⟨fun h ↦ ?_, pi_pow_le_factorial_of_eq_zero_or_seven_le⟩
  by_contra! hn
  have hlo : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.1
  have hhi : n ≤ 6 := by omega
  have h₃ := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) pi_gt_three.le n).trans h
  interval_cases n <;> norm_num [Nat.factorial] at h₃

/-- The multiple `t * (2 * π)` is at most `r * π` in absolute value exactly when `2 * |t| ≤ r`. -/
theorem abs_mul_two_pi_le_mul_pi_iff {t r : ℝ} : |t * (2 * π)| ≤ r * π ↔ 2 * |t| ≤ r := by
  rw [abs_mul, abs_of_pos two_pi_pos, ← mul_assoc, mul_le_mul_iff_left₀ pi_pos, mul_comm]

/-- An element of `(-π, 0)` is not an integer multiple of `π`. -/
theorem ne_intCast_mul_pi_of_mem_Ioo_neg_pi_zero {a : ℝ} (ha : a ∈ Set.Ioo (-π) 0) (k : ℤ) :
    a ≠ k * π :=
  mul_comm π (k : ℝ) ▸
    TauCeti.ne_mul_intCast_of_mem_Ioo pi_pos (m := -1) (by simpa using ha) k

/-- Half of an element of `(-2π, 0)` lies in `(-π, 0)`. -/
theorem div_two_mem_Ioo_neg_pi_zero {c : ℝ} (hc : c ∈ Set.Ioo (-(2 * π)) 0) :
    c / 2 ∈ Set.Ioo (-π) 0 :=
  ⟨by linarith [hc.1], by linarith [hc.2]⟩

end Real
