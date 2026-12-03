/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogarithmicWindows.PolynomialModulus

/-!
# Prime windows at the one-sided prime-sum scales

For `ε > 0` and all sufficiently large cutoffs `x`, the prime-window theorem supplies primes
congruent to `1` modulo `q₂(s)²` in windows of width `x ^ (ε / 6)` with nonnegative,
polynomially bounded starts. This is uniform in `s` satisfying `q₂(s) ≤ x ^ (33 * (q₀ * d))`,
both for the auxiliary prime pair and for the level prime.

The width and modulus are those in `New.Parameters.IsLargeScale.exists_isAdmissibleData`
in `grh/src/New/Reduction/Data/Existence.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Filter Real Set

namespace TauCeti.OneSidedBound.Parameters

/-- For `ε > 0` and all sufficiently large cutoffs `x`, if `q₂(s) ≤ x ^ (33 * (q₀ * d))`,
there is a prime `1 mod q₂(s)²` in every logarithmic window of width `x ^ (ε / 6)` whose
nonnegative start is at most the `B`-th power of the width. The threshold is uniform in `s`. -/
theorem eventually_exists_prime_log_mem_Icc_modEq_one (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ, P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) →
      ∀ U ∈ Icc 0 (((x : ℝ) ^ (ε / 6)) ^ B),
        ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Icc U (U + (x : ℝ) ^ (ε / 6)) := by
  have hε₆ : 0 < ε / 6 := by positivity
  obtain ⟨A, hA⟩ := exists_nat_ge ((66 : ℝ) * P.q₀ * P.d / (ε / 6))
  have hA' : (66 : ℝ) * P.q₀ * P.d ≤ (ε / 6) * A := by
    rw [mul_comm (ε / 6)]
    exact (div_le_iff₀ hε₆).mp hA
  have htop : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop hε₆).comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (LSeries.eventually_exists_prime_log_mem_Icc (max A B)),
    eventually_ge_atTop (1 : ℕ)] with x hwin hx s hs U hU
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hW : (1 : ℝ) ≤ (x : ℝ) ^ (ε / 6) := one_le_rpow hx' hε₆.le
  have hs' : (P.q₂ s : ℝ) ≤ (x : ℝ) ^ (33 * (P.q₀ * P.d) : ℕ) := by exact_mod_cast hs
  have hq₂ : (P.q₂ s : ℝ) ^ 2 ≤ ((x : ℝ) ^ (ε / 6)) ^ max A B := by
    calc
      (P.q₂ s : ℝ) ^ 2 ≤ ((x : ℝ) ^ (33 * (P.q₀ * P.d) : ℕ)) ^ 2 := by gcongr
      _ = (x : ℝ) ^ ((33 * (P.q₀ * P.d)) * 2 : ℕ) := (pow_mul _ _ _).symm
      _ ≤ ((x : ℝ) ^ (ε / 6)) ^ A := pow_le_rpow_pow_of_le_mul hx' (by
        push_cast
        nlinarith only [hA'])
      _ ≤ ((x : ℝ) ^ (ε / 6)) ^ max A B := pow_le_pow_right₀ hW (le_max_left A B)
  have : NeZero (P.q₂ s ^ 2) := by
    rw [q₂_def]
    exact ⟨pow_ne_zero _ (pow_ne_zero _ (Nat.mul_pos P.q₀_pos P.prime_d.pos).ne')⟩
  obtain ⟨p, hp, hc, hpI⟩ := hwin (q := P.q₂ s ^ 2) (by simpa only [Nat.cast_pow] using hq₂)
    U ⟨hU.1, hU.2.trans (pow_le_pow_right₀ hW (le_max_right A B))⟩ 1
  exact ⟨p, hp, (ZMod.natCast_eq_natCast_iff p 1 _).mp (by simpa using hc), hpI⟩

end TauCeti.OneSidedBound.Parameters
