/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PlaceFrobenius
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator

import TauCeti.RingTheory.Valuation.Ramification.Group

/-!
# The cyclotomic character on inertia groups of Galois groups

Let `L/K` be an extension of fields and `A` a valuation subring of `L`. Mathlib's inertia subgroup
of `A` in `Gal(L/K)` (`ValuationSubring.inertiaSubgroup`, a subgroup of the decomposition
subgroup) and Tau Ceti's inertia group of `A` for the action of `Gal(L/K)` on `L`
(`ValuationSubring.inertiaGroup`, the Frobenius elements for `q = 1`) are the same subgroup of
`Gal(L/K)`. So the triviality of the cyclotomic characters on the inertia groups at places prime
to `ℓ` (`ValuationSubring.cyclotomicCharacter_eq_one_of_mem_inertiaGroup`) holds on Mathlib's
inertia subgroups, on the tame generators of inertia, and, for a number field `E` and a field `Ω`
containing `E`, on the inertia `inertiaAbove E Ω T` above a set `T` of finite places of `E` not
above `ℓ`.

## Main results

* `ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup`: Tau Ceti's inertia group of
  `A` in `Gal(L/K)` is the image of Mathlib's inertia subgroup.
* `ValuationSubring.cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup`,
  `ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup`: the `ℓ`-adic and
  the mod `N` cyclotomic characters are trivial on Mathlib's inertia subgroup of `A` when `ℓ`, or
  `N`, is a unit at `A`.
* `ValuationSubring.IsTameGeneratorAt.cyclotomicCharacter_eq_one`: the cyclotomic character of a
  prime `ℓ` is trivial at a tame generator of inertia at a place not above `ℓ`.
* `TauCeti.GaloisRep.cyclotomicCharacter_eq_one_of_mem_inertiaAbove`: the cyclotomic character of
  `ℓ` is trivial on the inertia above a set of places of a number field not above `ℓ`.

## Provenance

The last two statements are adapted from `New.Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove`
(`src/Lib/ClassField/Global/CMSplittingCharacters.lean`) and from the part at `τ j` of
`New.Selmer.IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd`
(`src/New/Congruences/FirstOrder/EvenClasses.lean`), in the folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6. Here they are stated for any field `Ω`
containing `E` and Mathlib's inertia subgroups, and are proved through the comparison of the two
inertia groups, which is new.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace ValuationSubring

section Comparison

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)

/-- **The two inertia groups of a valuation subring agree.** The inertia group of `A` for the
action of `Gal(L/K)` on `L`, made of the elements of the decomposition group acting trivially on
the residue field, is the image in `Gal(L/K)` of Mathlib's inertia subgroup of `A`. -/
theorem inertiaGroup_algEquiv_eq_map_inertiaSubgroup :
    A.inertiaGroup (L ≃ₐ[K] L) = (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype := by
  ext σ
  rw [mem_inertiaGroup_iff, isFrob_iff, mem_map_inertiaSubgroup_iff]
  -- both decomposition groups are the stabilizer of `A`
  refine and_congr ?_ (forall₂_congr fun x _ ↦ ?_)
  · rw [mem_decompositionGroup_iff, MulAction.mem_stabilizer_iff]
  · rw [pow_one, AlgEquiv.smul_def]

variable {A} {σ : L ≃ₐ[K] L}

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

namespace TauCeti.GaloisRep

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] {T : Set (HeightOneSpectrum (𝓞 E))}
  {g : Ω ≃ₐ[E] Ω}

/-- **The cyclotomic character on inertia away from `ℓ`.** If no place of the set `T` of finite
places of the number field `E` lies above the prime `ℓ`, the `ℓ`-adic cyclotomic character of
`Gal(Ω/E)` is trivial on the inertia above `T`. -/
theorem cyclotomicCharacter_eq_one_of_mem_inertiaAbove {ℓ : ℕ} [Fact ℓ.Prime]
    (hT : ∀ v ∈ T, (ℓ : 𝓞 E) ∉ v.asIdeal) (hg : g ∈ inertiaAbove E Ω T) :
    cyclotomicCharacter Ω ℓ g.toRingEquiv = 1 := by
  obtain ⟨v, hv, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
  exact hA.cyclotomicCharacter_eq_one_of_mem_map_inertiaSubgroup (hT v hv) hgA

end TauCeti.GaloisRep
