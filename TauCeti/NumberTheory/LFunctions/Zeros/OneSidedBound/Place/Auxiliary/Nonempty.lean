/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.AuxiliaryLevelNorm

/-!
# Existence of an auxiliary place

An admissible datum has at least one auxiliary place (`auxiliaryPrimePlaces_nonempty`): the
auxiliary level ideal has norm greater than `1`, so it is proper and lies in a maximal ideal.
This is kept apart from `Place.Auxiliary.Level`, which does not import the norm computation.
-/

public section

open Ideal IsDedekindDomain

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

/-- There is an auxiliary place: the auxiliary level factor is not a unit of the host. -/
theorem auxiliaryPrimePlaces_nonempty : D.auxiliaryPrimePlaces.Nonempty := by
  have h0 := D.prime_p₀.two_le
  have h1 := D.prime_p₁.two_le
  -- the two auxiliary primes are distinct, so one of them is at least `3`
  have hp3 : 3 ≤ D.p₀ ∨ 3 ≤ D.p₁ := by have := D.p₀_ne_p₁; omega
  have hp : (2 * 1) ^ 2 < D.p₀ * D.p₁ := by
    rcases hp3 with h | h
    · exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul h h1)
    · exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul h0 h)
  have hlt := (D.pow_lt_absNorm_auxiliaryLevel_iff 1).2 hp
  rw [← D.auxiliaryLevelFactor_def] at hlt
  have hne : span {D.auxiliaryLevelFactor} ≠ ⊤ := fun h ↦ by
    rw [h, absNorm_top] at hlt
    exact hlt.not_ge (Nat.one_le_pow _ _ (by norm_num))
  obtain ⟨M, hM, hle⟩ := exists_le_maximal _ hne
  have hmem : D.auxiliaryLevelFactor ∈ M := hle (mem_span_singleton_self _)
  exact ⟨⟨M, hM.isPrime, fun h ↦ D.auxiliaryLevelFactor_ne_zero (by rwa [h] at hmem)⟩,
    D.mem_auxiliaryPrimePlaces_iff.2 hmem⟩

end TauCeti.OneSidedBound.AdmissibleData
