/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.Algebra.BigOperators.Associated

/-!
# Logarithmic norms of prime divisors of an ideal

The product of distinct prime ideals dividing a nonzero ideal divides that ideal, so the
product of their absolute norms is at most the norm of the ideal. Taking logarithms bounds the
sum of the prime logarithmic norms by the logarithmic norm of the original ideal.

For products of fractional ideal powers, the logarithmic norm is a signed sum of the
logarithmic norms of the factors.
-/

public section

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

namespace FractionalIdeal

/-- The logarithmic norm of a product of integer powers of fractional ideals is the sum of the
logarithmic norms weighted by the exponents. Only factors with nonzero exponent must be nonzero. -/
theorem log_absNorm_prod_zpow {R K ι : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Finset ι) (I : ι → FractionalIdeal R⁰ K) (n : ι → ℤ)
    (hI : ∀ i ∈ S, n i ≠ 0 → I i ≠ 0) :
    Real.log (absNorm (∏ i ∈ S, I i ^ n i) : ℝ) =
      ∑ i ∈ S, (n i : ℝ) * Real.log (absNorm (I i) : ℝ) := by
  rw [map_prod, Rat.cast_prod, Real.log_prod]
  · simp only [map_zpow₀, Rat.cast_zpow, Real.log_zpow]
  · intro i hi
    by_cases hn : n i = 0
    · simp [hn]
    · rw [map_zpow₀, Rat.cast_zpow]
      exact zpow_ne_zero _ (Rat.cast_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr (hI i hi hn)))

end FractionalIdeal

namespace TauCeti
variable {K : Type*} [Field K] [NumberField K]

/-- The absolute norms of distinct primes dividing a nonzero ideal `I` multiply to at most
`N(I)`. -/
theorem prod_absNorm_le_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    {s : Finset (Ideal (𝓞 K))} (hprime : ∀ P ∈ s, Prime P) (hdvd : ∀ P ∈ s, P ∣ I) :
    ∏ P ∈ s, Ideal.absNorm P ≤ Ideal.absNorm I := by
  rw [← map_prod]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))
    (map_dvd Ideal.absNorm (Finset.prod_primes_dvd I hprime hdvd))

/-- The sum of logarithmic norms of distinct prime divisors is at most the logarithmic norm
of the nonzero ideal they divide. -/
theorem sum_log_absNorm_le_log_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : ∀ P ∈ S, P.asIdeal ∣ I) :
    ∑ P ∈ S, Real.log (Ideal.absNorm P.asIdeal) ≤ Real.log (Ideal.absNorm I) := by
  classical
  have hN : ∏ P ∈ S, Ideal.absNorm P.asIdeal ≤ Ideal.absNorm I := by
    rw [← Finset.prod_image (f := Ideal.absNorm)
      (fun _ _ _ _ h ↦ HeightOneSpectrum.asIdeal_injective h)]
    refine prod_absNorm_le_absNorm hI (fun P hP ↦ ?_) (fun P hP ↦ ?_) <;>
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    · exact Q.prime
    · exact hS Q hQ
  rw [← Real.log_prod (fun P _ ↦ by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot))]
  apply Real.log_le_log
  · apply Finset.prod_pos
    intro P _
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
  · exact_mod_cast hN

end TauCeti
