/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogarithmicWindows.FixedPrimeSupport

/-!
# Prime windows at the one-sided prime-sum scales

At cutoff `x` the modulus `q₂(s)²` is polynomially bounded in `x` and has prime factors
in those of `q₀d`. At width `x ^ (ε / 6)`, the fixed-support window theorem thus supplies
primes uniformly in `s`, both for the auxiliary prime pair and for the level prime.

The width and modulus are those in `New.Parameters.IsLargeScale.exists_isAdmissibleData`
in `grh/src/New/Reduction/Data/Existence.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Filter Real Set

namespace TauCeti.OneSidedBound.Parameters

/-- At all sufficiently large cutoffs `x`, if `q₂(s)` satisfies its polynomial bound,
there is a prime `1 mod q₂(s)²` in every logarithmic window of width `x ^ (ε / 6)` whose
nonnegative start is at most the `B`-th power of the width. The threshold is uniform in `s`. -/
theorem eventually_exists_prime_log_mem_Icc_modEq_one (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ, P.q₂ s ≤ x ^ (33 * (P.q₀ * P.d)) →
      ∀ U ∈ Icc 0 (((x : ℝ) ^ (ε / 6)) ^ B),
        ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Icc U (U + (x : ℝ) ^ (ε / 6)) := by
  let m := P.q₀ * P.d
  let : NeZero m := ⟨(Nat.mul_pos P.q₀_pos P.prime_d.pos).ne'⟩
  have hε₆ : 0 < ε / 6 := by positivity
  obtain ⟨A, hA⟩ := exists_nat_ge ((66 * (m : ℝ)) / (ε / 6))
  have htop : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop hε₆).comp tendsto_natCast_atTop_atTop
  have hwindow := LSeries.eventually_exists_prime_log_mem_Icc_of_primeFactors_subset
    m.primeFactors (max A B)
  filter_upwards [htop.eventually hwindow, eventually_ge_atTop (1 : ℕ)] with x hwin hx s hs U hU
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hW : (1 : ℝ) ≤ (x : ℝ) ^ (ε / 6) := one_le_rpow hx' hε₆.le
  have hq₂ : (P.q₂ s : ℝ) ^ 2 ≤ ((x : ℝ) ^ (ε / 6)) ^ max A B := by
    calc
      _ ≤ ((x : ℝ) ^ (33 * m : ℕ)) ^ 2 := by
        gcongr
        exact_mod_cast hs
      _ = (x : ℝ) ^ (66 * (m : ℝ)) := by
        rw [← pow_mul, ← rpow_natCast]
        push_cast
        ring_nf
      _ ≤ ((x : ℝ) ^ (ε / 6)) ^ max A B := by
        rw [← rpow_mul_natCast (Nat.cast_nonneg x)]
        apply rpow_le_rpow_of_exponent_le hx'
        rw [mul_comm (ε / 6)]
        exact ((div_le_iff₀ hε₆).mp hA).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left A B)) hε₆.le)
  have hlevel : m ^ ((s + 6) * 2) = P.q₂ s ^ 2 := by rw [q₂_def, pow_mul]
  have hsupport : (m ^ ((s + 6) * 2)).primeFactors ⊆ m.primeFactors := by
    rw [Nat.primeFactors_pow _ (by positivity)]
  obtain ⟨p, hp, hc, hpI⟩ := hwin hsupport (by simpa only [hlevel, Nat.cast_pow] using hq₂)
    U ⟨hU.1, hU.2.trans (pow_le_pow_right₀ hW (le_max_right A B))⟩ 1
  have hmod := (ZMod.natCast_eq_natCast_iff p 1 _).mp (by simpa using hc)
  exact ⟨p, hp, hlevel ▸ hmod, hpI⟩

end TauCeti.OneSidedBound.Parameters
