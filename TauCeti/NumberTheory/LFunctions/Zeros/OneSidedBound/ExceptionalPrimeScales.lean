/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CycleBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Tower and cutoff bounds for marked Frobenius cycles

The ternary tower factor `l₀` bounds the number of powers of a prime needed to reach the
length of the lift chain. At the same time, raising the smaller cutoff to `3 * l₀ ^ 2`
costs at most the square root of the larger cutoff. Together these estimates bound the
step-size factor in the degree condition for the marked-prime Hecke operator.

The numerical targets are `New.Data.x₁_pow_le_sqrt_b` and `New.Data.m_pow_le_two_pow_l₀`
in `New/Reduction/Data/Sizes.lean` of [lsernau/grh-lean][short-proof], with the application
in `New.Data.isLargeDegree_of_le_card` of `New/UpperBound/Divisibility/MarkOperator.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

private theorem cutoff_log_bounds : 35 ≤ log (D.x₁ : ℝ) ∧ 32 * log (x : ℝ) ≤ log (D.x₁ : ℝ) := by
  have hx : (3 : ℝ) ≤ x := calc
    3 ≤ 64 := by norm_num
    _ ≤ log (D.b : ℝ) := D.sixty_four_le_log_b
    _ ≤ log (D.b : ℝ) ^ (100 : ℕ) := le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide)
    _ ≤ x := D.log_b_pow_le
  have hlog : 1 ≤ log (x : ℝ) := (le_log_iff_exp_le (Nat.cast_pos.mpr D.x_pos)).2
    (exp_one_lt_three.le.trans hx)
  have hpow : (x : ℝ) ^ (10 ^ 6 : ℕ) ≤ D.x₁ := by exact_mod_cast D.pow_x_le_x₁
  have hsep : (10 ^ 6 : ℝ) * log (x : ℝ) ≤ log (D.x₁ : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using le_log_of_pow_le (Nat.cast_pos.mpr D.x_pos) hpow
  constructor <;> linarith

/-- The tower exponent is at most the logarithm of the second cutoff. -/
theorem towerExp_le_log_x₁ : ((22 * D.e : ℕ) : ℝ) ≤ log (D.x₁ : ℝ) :=
  D.exponent_le.trans D.cutoff_log_bounds.2

/-- The second cutoff raised to `3 * l₀²` is at most the square root of the larger cutoff. -/
theorem x₁_pow_l₀_le_sqrt_b : (D.x₁ : ℝ) ^ (3 * l₀ (22 * D.e) ^ 2) ≤ √(D.b : ℝ) :=
  cutoff_pow_l₀_le_sqrt (Nat.cast_pos.mpr D.x₁_pos) D.cutoff_log_bounds.1 D.towerExp_le_log_x₁
    (Nat.cast_pos.mpr D.b_pos) D.log_x₁_pow_le

/-- For chain length `m = 2 ^ e` and tower exponent `s = 22 * e`, one has `m ^ 594 ≤ 2 ^ l₀(s)`. -/
theorem chainLength_pow_594_le_two_pow_l₀ : ((2 : ℕ) ^ D.e) ^ 594 ≤ 2 ^ l₀ (22 * D.e) := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := lt_l₀ (22 * D.e); omega)

/-- The ceiling logarithm of the chain length in any base is bounded by `l₀`. -/
theorem clog_chainLength_le_l₀ (p : ℕ) : Nat.clog p (2 ^ D.e) ≤ l₀ (22 * D.e) := by
  rcases le_or_gt p 1 with hp | hp
  · simp [Nat.clog_of_left_le_one hp]
  apply Nat.clog_le_of_le_pow
  calc
    (2 : ℕ) ^ D.e ≤ ((2 : ℕ) ^ D.e) ^ 594 := Nat.le_self_pow (by decide) _
    _ ≤ 2 ^ l₀ (22 * D.e) := D.chainLength_pow_594_le_two_pow_l₀
    _ ≤ p ^ l₀ (22 * D.e) := Nat.pow_le_pow_left hp _

/-- For a marked-cycle step `p ^ j` with `p` at most the second cutoff and `j ≤ l₀`,
the step-size factor in the Hecke degree condition is at most the square root of `b`. -/
theorem frobeniusStep_pow_le_sqrt_b {p j : ℕ} (hp : p ≤ D.x₁) (hj : j ≤ l₀ (22 * D.e)) :
    ((p : ℝ) ^ j) ^ (3 * Nat.clog p (2 ^ D.e)) ≤ √(D.b : ℝ) := by
  have hclog := D.clog_chainLength_le_l₀ p
  have hexp : j * (3 * Nat.clog p (2 ^ D.e)) ≤ 3 * l₀ (22 * D.e) ^ 2 := calc
    _ = 3 * (j * Nat.clog p (2 ^ D.e)) := by ac_rfl
    _ ≤ 3 * l₀ (22 * D.e) ^ 2 := by
      rw [sq]
      gcongr
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg p) (Nat.cast_le.mpr hp) _).trans
    ((pow_le_pow_right₀ (Nat.one_le_cast.mpr D.x₁_pos) hexp).trans D.x₁_pow_l₀_le_sqrt_b)

end TauCeti.OneSidedBound.AdmissibleData
