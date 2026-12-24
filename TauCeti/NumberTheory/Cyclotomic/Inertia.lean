/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Place.Frobenius
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

/-!
# The cyclotomic character on inertia groups of Galois groups

Let `L/K` be an extension of fields and `A` a valuation subring of `L`. Mathlib's inertia subgroup
of `A` in `Gal(L/K)` (`ValuationSubring.inertiaSubgroup`, a subgroup of the decomposition
subgroup) and Tau Ceti's inertia group of `A` for the action of `Gal(L/K)` on `L`
(`ValuationSubring.inertiaGroup`, the Frobenius elements for `q = 1`) are the same subgroup of
`Gal(L/K)` (`ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup`). So the triviality
of the cyclotomic characters on the inertia groups at places prime to `ℓ`
(`ValuationSubring.cyclotomicCharacter_eq_one_of_mem_inertiaGroup`) holds on Mathlib's inertia
subgroups and on the tame generators of inertia. For the inertia above a set of finite places of a
number field, see `TauCeti/NumberTheory/NumberField/AbsoluteGaloisGroup/Inertia/Cyclotomic.lean`.

## Main results

* `ValuationSubring.cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup`,
  `ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup`: the `ℓ`-adic and
  the mod `N` cyclotomic characters are trivial on Mathlib's inertia subgroup of `A` when `ℓ`, or
  `N`, is a unit at `A`.
* `ValuationSubring.IsTameGeneratorAt.cyclotomicCharacter_eq_one`: the cyclotomic character of a
  prime `ℓ` is trivial at a tame generator of inertia at a place not above `ℓ`.

## Provenance

`ValuationSubring.IsTameGeneratorAt.cyclotomicCharacter_eq_one` is adapted from the part at `τ j`
of `New.Selmer.IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd`
(`src/New/Congruences/FirstOrder/EvenClasses.lean`), in the folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6. Here it is stated for the tame generators
of any extension of the fraction field of a Dedekind domain, and is proved through the comparison
of the two inertia groups.
-/

public section

open IsDedekindDomain
open scoped Pointwise

namespace ValuationSubring

section Comparison

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A : ValuationSubring L} {σ : L ≃ₐ[K] L}

/-- **The `ℓ`-adic cyclotomic character is trivial on Mathlib's inertia subgroup** of `A` when the
prime `ℓ` is a unit at `A`. -/
theorem cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup
    (hσ : σ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype) {l : ℕ}
    [Fact l.Prime] (hl : A.valuation l = 1) : cyclotomicCharacter L l σ.toRingEquiv = 1 :=
  cyclotomicCharacter_eq_one_of_mem_inertiaGroup
    ((inertiaGroup_algEquiv_eq_map_inertiaSubgroup A).ge hσ) hl

/-- **The mod `N` cyclotomic character is trivial on Mathlib's inertia subgroup** of `A` when `N`
is a unit at `A`. -/
theorem modularCyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup
    (hσ : σ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype) {N : ℕ} [NeZero N]
    (hn : Nat.card (rootsOfUnity N L) = N) (hN : A.valuation N = 1) :
    modularCyclotomicCharacter L hn σ.toRingEquiv = 1 :=
  modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup
    ((inertiaGroup_algEquiv_eq_map_inertiaSubgroup A).ge hσ) hn hN

end Comparison

section Centered

variable {B K L : Type*} [CommRing B] [Field K] [Field L] [Algebra K L] [Algebra B L]
  {A : ValuationSubring L} {P : Ideal B} {σ : L ≃ₐ[K] L}

/-- **The cyclotomic character on inertia at a place prime to `ℓ`.** If `A` is centred at a prime
`P` of `B` not containing the prime `ℓ`, the `ℓ`-adic cyclotomic character is trivial on Mathlib's
inertia subgroup of `A`. -/
theorem IsCenteredAt.cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup
    (hA : A.IsCenteredAt P) {l : ℕ} [Fact l.Prime] (hl : (l : B) ∉ P)
    (hσ : σ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype) :
    cyclotomicCharacter L l σ.toRingEquiv = 1 :=
  ValuationSubring.cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup hσ
    ((hA.valuation_natCast_eq_one_iff l).mpr hl)

end Centered

section Tame

variable {R K Ω : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] {A : ValuationSubring Ω}
  {v : HeightOneSpectrum R} {γ : Ω ≃ₐ[K] Ω}

/-- **The cyclotomic character at a tame generator.** At a place `A` centred at a place `v` not
above the prime `ℓ`, the `ℓ`-adic cyclotomic character is trivial at a tame generator of inertia,
which lies in the inertia group. -/
theorem IsTameGeneratorAt.cyclotomicCharacter_eq_one (hγ : A.IsTameGeneratorAt v γ)
    (hA : A.IsCenteredAt v.asIdeal) {l : ℕ} [Fact l.Prime] (hl : (l : R) ∉ v.asIdeal) :
    cyclotomicCharacter Ω l γ.toRingEquiv = 1 :=
  hA.cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup hl hγ.mem_inertia

end Tame

end ValuationSubring
