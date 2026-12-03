/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic search bounds for the level primes

For windows of width `W = x^(ε/6)`, the progression modulus and the upper bound on the
level-window start both fit under a fixed power of `W`. The estimate applies when the
logarithmic scale `L` lies between `x^ε` and `√x`, not just at a prescribed rounding of `x^ε`.

These are the level-prime window estimates in `New.Parameters.IsLargeScale.exists_isAdmissibleData`
in `grh/src/New/Reduction/Data/Existence.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

namespace TauCeti.OneSidedBound

open Filter Real

/-- A modulus bounded by `x^k` has square at most the `A`-th power of the logarithmic
window width `x^(ε/6)` as soon as `x ≥ 1` and `2k ≤ (ε/6) A`. -/
theorem sq_modulus_le_window_pow {q x k A : ℕ} {ε : ℝ} (hx : 1 ≤ x)
    (hq : q ≤ x ^ k) (hA : 2 * (k : ℝ) ≤ (ε / 6) * A) :
    (q : ℝ) ^ 2 ≤ ((x : ℝ) ^ (ε / 6)) ^ A := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hq' : (q : ℝ) ≤ (x : ℝ) ^ k := by exact_mod_cast hq
  calc
    (q : ℝ) ^ 2 ≤ ((x : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq' _
    _ = (x : ℝ) ^ (k * 2) := (pow_mul _ _ _).symm
    _ ≤ ((x : ℝ) ^ (ε / 6)) ^ A := pow_le_rpow_pow_of_le_mul hx' (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm (k : ℝ) 2] using hA)

/-- At sufficiently large integer cutoffs `x`, put `W = x^(ε/6)`. If `q ≤ x^k`, the lift
count `m` is at most `2√x`, and `x^ε ≤ L ≤ √x`, a fixed power of `W` bounds both the
progression modulus `q²` and the level-window endpoint cap `24 * m * L`. The width satisfies
`W ≤ √L` and `W^6 ≤ L`, and `L` is at least `7`. For the level primes, take `L = log b`. -/
theorem eventually_level_prime_window_bounds (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ, ∀ᶠ x : ℕ in atTop, ∀ {q m : ℕ} {L : ℝ},
      q ≤ x ^ k → (m : ℝ) ≤ 2 * √(x : ℝ) → (x : ℝ) ^ ε ≤ L → L ^ 2 ≤ x →
      let W := (x : ℝ) ^ (ε / 6)
      7 ≤ L ∧ W ^ 6 ≤ L ∧ W ≤ √L ∧ (q : ℝ) ^ 2 ≤ W ^ A ∧ 24 * m * L ≤ W ^ A := by
  obtain ⟨A, hA⟩ := exists_nat_ge (max (2 * (k : ℝ)) 2 / (ε / 6))
  have hA' : max (2 * (k : ℝ)) 2 ≤ (ε / 6) * A := by
    simpa only [mul_comm (A : ℝ)] using (div_le_iff₀ (by positivity : 0 < ε / 6)).mp hA
  refine ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop (48 : ℕ),
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 7]
    with x hx hxε q m L hq hm hlo hhi
  have hx' : (48 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hx₁ : (1 : ℝ) ≤ x := by linarith
  let W := (x : ℝ) ^ (ε / 6)
  have hW : 1 ≤ W := one_le_rpow hx₁ (by positivity)
  have hW₆ : W ^ 6 ≤ L := by
    have hwidth : W ^ 6 = (x : ℝ) ^ ε := by
      dsimp only [W]
      rw [← rpow_mul_natCast hx₀]
      norm_num
    exact hwidth.trans_le hlo
  have hW₂ : W ^ 2 ≤ W ^ 6 := pow_le_pow_right₀ hW (by decide)
  refine ⟨hxε.trans hlo, hW₆, le_sqrt_of_sq_le (hW₂.trans hW₆),
    sq_modulus_le_window_pow ((by decide : 1 ≤ 48).trans hx) hq ((le_max_left _ _).trans hA'), ?_⟩
  have hL : L ≤ √(x : ℝ) := le_sqrt_of_sq_le hhi
  have hL₀ : 0 ≤ L := (rpow_nonneg hx₀ ε).trans hlo
  calc
    24 * (m : ℝ) * L ≤ 24 * (2 * √(x : ℝ)) * √(x : ℝ) := by gcongr
    _ = 48 * (x : ℝ) := by simp only [mul_assoc, mul_self_sqrt hx₀]; ring
    _ ≤ (x : ℝ) ^ 2 := by nlinarith
    _ ≤ W ^ A := pow_le_rpow_pow_of_le_mul hx₁ (by
      simpa using (le_max_right _ _).trans hA')

end TauCeti.OneSidedBound
