/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.AuxiliaryReductionOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Separation of the small primes from the theta-lift levels

The primes at or below the second cutoff do not divide the rational modulus of the
auxiliary and principal levels. Consequently their finite places are outside the chosen
level supports, so a local integral subgroup supported there is not constrained by those
level conditions.

This is the prime separation used in `New.Data.IsMarked.not_dvd_M_mul_N` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/MarkedPrimes.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open TauCeti.NumberField
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

/-- A prime up to the second cutoff divides none of the three level primes. -/
theorem not_dvd_level_modulus_of_prime_le_second_cutoff {p : ℕ} (hp : p.Prime)
    (hpX : p ≤ D.x₁) : ¬ p ∣ D.p₀ * D.p₁ * D.N := by
  have hXb : D.x₁ ≤ D.b :=
    (Nat.le_self_pow (by decide : 10 ^ 6 ≠ 0) _).trans D.pow_x₁_le_b
  have hpb := hpX.trans hXb
  have hb : 1 < D.b := hp.one_lt.trans_le hpb
  have haux : p < D.b ^ 10 := hpb.trans_lt (lt_self_pow₀ hb (by decide))
  have hN : p < D.N := (hpb.trans_lt (lt_self_pow₀ hb (by decide : 1 < 101))).trans_le
    D.pow_101_le_level
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact (haux.trans_le D.p₀_mem.1).ne (Nat.prime_dvd_prime_iff_eq hp D.prime_p₀ |>.mp h)
    · exact (haux.trans_le D.p₁_mem.1).ne (Nat.prime_dvd_prime_iff_eq hp D.prime_p₁ |>.mp h)
  · exact hN.ne (Nat.prime_dvd_prime_iff_eq hp D.prime_N |>.mp h)

local notation "E" => P.hostField (22 * D.e)

/-- The full rational level modulus is outside every prime ideal of the host over a prime up to
the second cutoff. This also excludes the primes supporting the conjugate level factors. -/
theorem natCast_level_modulus_notMem {p : ℕ} (hp : p.Prime) (hpX : p ≤ D.x₁)
    {w : HeightOneSpectrum (𝓞 E)} (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    ((D.p₀ * D.p₁ * D.N : ℕ) : 𝓞 E) ∉ w.asIdeal := by
  let : Fact p.Prime := ⟨hp⟩
  let := (liesOver_span_natCast_iff w.isPrime.ne_top).mpr hw
  intro h
  have hspan := (w.asIdeal.mem_of_liesOver (Ideal.span {(p : ℤ)})
    ((D.p₀ * D.p₁ * D.N : ℕ) : ℤ)).mpr (by simpa only [map_natCast] using h)
  exact D.not_dvd_level_modulus_of_prime_le_second_cutoff hp hpX
    (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hspan))

/-- Finite places over a prime up to the second cutoff are disjoint from the union of the
chosen auxiliary places and the places of the level factor. -/
theorem disjoint_primesOver_auxiliaryPrimePlaces_union_levelPrimePlaces {p : ℕ} [Fact p.Prime]
    (hpX : p ≤ D.x₁) :
    Disjoint (↑(heightOneSpectrumPrimesOverFinset E p) : Set (HeightOneSpectrum (𝓞 E)))
      (↑D.auxiliaryPrimePlaces ∪ ↑D.levelPrimePlaces) := by
  refine Set.disjoint_left.mpr fun w hw hlevel ↦ ?_
  apply D.natCast_level_modulus_notMem Fact.out hpX
    (mem_heightOneSpectrumPrimesOverFinset_iff.mp hw)
  rw [Nat.cast_mul]
  rcases hlevel with haux | hN
  · apply w.asIdeal.mul_mem_right
    have heq := congrArg (algebraMap (𝓞 P.baseField) (𝓞 E)) D.πM_mul_conj
    simp only [map_mul, map_natCast] at heq
    rw [Nat.cast_mul, ← heq]
    exact w.asIdeal.mul_mem_left _ (D.mem_auxiliaryPrimePlaces_iff.mp haux)
  · apply w.asIdeal.mul_mem_left
    rw [← D.πN_mul_conj]
    exact w.asIdeal.mul_mem_right _ (D.mem_levelPrimePlaces_iff.mp hN)

end TauCeti.OneSidedBound.AdmissibleData
