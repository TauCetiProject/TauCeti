/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SearchModulus

/-!
# Sizes of the parameter constant and of the cyclotomic field of admissible data

For admissible data at the cutoffs `x ≤ x₁ ≤ b`, with chain length `m = 2 ^ e`, tower exponent
`s = 22 e` and tower degree `T = towerDeg s`:

* the parameter constant satisfies `max (64, d, q₀, φ(q₀)) ≤ C_P ≤ log b`;
* the cyclotomic level `q₁ = q₀ T` and its totient `f = φ(q₁) = φ(q₀) T` satisfy
  `x ^ 11 ≤ m ^ 22 ≤ T ≤ f ≤ q₁ ≤ x ^ 12`, and `f` is even;
* the progression modulus satisfies `q₂ ≤ x ^ (33 q₀ d)`.

The upper bound `T ≤ x ^ 11 (log b) ^ (1 / 5)` is
`TauCeti.OneSidedBound.AdmissibleData.towerDeg_le_pow_mul_log_rpow`.

These are the scale and field inequalities of `New.Data` in `New/Reduction/Data/` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Real

namespace TauCeti.OneSidedBound

open scoped NNReal

/-- The parameter constant dominates `64`, the quadratic prime, the base modulus and its
totient. -/
theorem Parameters.max_totient_le_constantBound (P : Parameters) (vacuumBound : ℝ≥0) :
    max 64 (max (P.d : ℝ) (max (P.q₀ : ℝ) (P.q₀.totient : ℝ))) ≤
      P.constantBound vacuumBound := by
  have h := P.max_le_constantBound vacuumBound
  simp only [max_le_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2, P.totient_le_constantBound vacuumBound⟩

namespace AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The parameter constant is at most the logarithm of the large cutoff. -/
theorem constantBound_le_log_b (D : AdmissibleData P vacuumBound x) :
    P.constantBound vacuumBound ≤ log (D.b : ℝ) :=
  P.constantBound_le_log vacuumBound D.constant_le

/-- The eleventh power of the short cutoff is at most the `22`nd power of the chain length. -/
theorem pow_eleven_le_chainLength_pow (D : AdmissibleData P vacuumBound x) :
    x ^ 11 ≤ ((2 : ℕ) ^ D.e) ^ 22 := by
  rw [show 22 = 2 * 11 from rfl, pow_mul]
  exact Nat.pow_le_pow_left D.chainLength_sq_mem.1 11

/-- The `22`nd power of the chain length is at most the tower degree. -/
theorem chainLength_pow_le_towerDeg (D : AdmissibleData P vacuumBound x) :
    ((2 : ℕ) ^ D.e) ^ 22 ≤ towerDeg (22 * D.e) := by
  rw [← pow_mul, mul_comm]
  exact two_pow_le_towerDeg _

/-- The tower degree is at most the totient of the cyclotomic level. -/
theorem towerDeg_le_totient_q₁ (D : AdmissibleData P vacuumBound x) :
    towerDeg (22 * D.e) ≤ (P.q₁ (22 * D.e)).totient := by
  rw [P.totient_q₁]
  exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr P.q₀_pos)

/-- The cyclotomic level is at most `x ^ 12`. -/
theorem q₁_le_pow_twelve (D : AdmissibleData P vacuumBound x) :
    (P.q₁ (22 * D.e) : ℝ) ≤ (x : ℝ) ^ 12 := by
  have hd : (1 : ℝ) ≤ P.d := by exact_mod_cast P.sixty_four_lt_d.le.trans' (by decide)
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hd).trans D.d_mul_q₁_le_pow_twelve

/-- **The field sizes.** `x ^ 11 ≤ T ≤ φ(q₁) ≤ q₁ ≤ x ^ 12` for the tower degree `T`. -/
theorem pow_eleven_le_towerDeg_and_totient_q₁_le_pow_twelve
    (D : AdmissibleData P vacuumBound x) :
    x ^ 11 ≤ towerDeg (22 * D.e) ∧ (P.q₁ (22 * D.e)).totient ≤ x ^ 12 := by
  refine ⟨D.pow_eleven_le_chainLength_pow.trans D.chainLength_pow_le_towerDeg, ?_⟩
  exact_mod_cast (Nat.cast_le.mpr (Nat.totient_le _)).trans D.q₁_le_pow_twelve

/-- The totient of the cyclotomic level is even. -/
theorem even_totient_q₁ (D : AdmissibleData P vacuumBound x) :
    Even (P.q₁ (22 * D.e)).totient := by
  refine Nat.totient_even ?_
  have h3 : 3 ≤ towerDeg (22 * D.e) := by
    rw [towerDeg_def]
    have := Nat.one_le_two_pow (n := 22 * D.e)
    have : 0 < l₀ (22 * D.e) := by rw [l₀_def]; positivity
    nlinarith
  rw [P.q₁_def]
  exact h3.trans_lt' (by decide) |>.trans_le (Nat.le_mul_of_pos_left _ P.q₀_pos)

/-- The progression modulus is at most `x ^ (33 * (q₀ * d))`. -/
theorem q₂_le (D : AdmissibleData P vacuumBound x) :
    P.q₂ (22 * D.e) ≤ x ^ (33 * (P.q₀ * P.d)) :=
  P.q₂_le (by have := D.three_pow_eight_le_cutoff; omega) D.exponent_le

end AdmissibleData

end TauCeti.OneSidedBound
