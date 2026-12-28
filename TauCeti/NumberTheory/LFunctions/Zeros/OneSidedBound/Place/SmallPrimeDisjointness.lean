/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Separation of the small primes, the auxiliary places and the level places

The primes at or below the second cutoff do not divide the rational modulus of the
auxiliary and principal levels. Consequently their finite places are outside the chosen
level supports, so a local integral subgroup supported there is not constrained by those
level conditions.

The two level supports are also separated from each other: neither an auxiliary place nor its
conjugate is a place of the level factor `π_N`, because the rational level prime `N` is coprime to
the auxiliary level factor.

The separation of the small primes is the one used in `New.Data.IsMarked.not_dvd_M_mul_N` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/MarkedPrimes.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean
-/

public section

open IsDedekindDomain NumberField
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
  exact mt (w.asIdeal.natCast_mem_iff_dvd_of_liesOver (p := p)).mp
    (D.not_dvd_level_modulus_of_prime_le_second_cutoff hp hpX)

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
  · exact w.asIdeal.mul_mem_right _ (D.natCast_mem_of_mem_auxiliaryPrimePlaces haux)
  · exact w.asIdeal.mul_mem_left _
      (D.natCast_levelPrime_mem_of_πN_mem (D.mem_levelPrimePlaces_iff.mp hN))

/-- An auxiliary place is not a place of the level factor `π_N`, as the level prime `N` is coprime
to the auxiliary level factor. -/
theorem notMem_levelPrimePlaces_of_mem_auxiliaryPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) : w ∉ D.levelPrimePlaces := fun h ↦
  D.notMem_auxiliaryPrimePlaces_of_levelPrime_mem
    (D.natCast_levelPrime_mem_of_πN_mem (D.mem_levelPrimePlaces_iff.mp h)) hw

/-- The conjugate of an auxiliary place is not a place of the level factor `π_N`: a place and its
conjugate lie above the same rational prime, and `N` is coprime to the auxiliary level factor. -/
theorem conjPlace_notMem_levelPrimePlaces_of_mem_auxiliaryPrimePlaces
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ D.auxiliaryPrimePlaces) :
    w.conjPlace ∉ D.levelPrimePlaces := fun h ↦
  D.notMem_auxiliaryPrimePlaces_of_levelPrime_mem
    ((HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff w _).mp
      (D.natCast_levelPrime_mem_of_πN_mem (D.mem_levelPrimePlaces_iff.mp h))) hw

end TauCeti.OneSidedBound.AdmissibleData
