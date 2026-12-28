/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Cyclotomic.Place.Frobenius
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

import TauCeti.Data.ZMod.Pow
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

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
* `TauCeti.GaloisRep.localModularCyclotomicCharacter_mul_eq_one_of_mem_inertiaGroup`: at a place `A`
  of the algebraic closure of a field, an element of inertia with trivial cyclotomic character mod
  `m` has trivial cyclotomic character mod `m a` for every unit `a` at `A`.
* `TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_one_of_mem_inertiaGroup`: at a place above
  the prime `l`, an element of inertia whose `l`-adic cyclotomic character is an integer
  `a ≡ 1 mod N` has trivial cyclotomic character mod `N`.

## Provenance

`ValuationSubring.IsTameGeneratorAt.cyclotomicCharacter_eq_one` is adapted from the part at `τ j`
of `New.Selmer.IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd`
(`src/New/Congruences/FirstOrder/EvenClasses.lean`), in the folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6. Here it is stated for the tame generators
of any extension of the fraction field of a Dedekind domain, and is proved through the comparison
of the two inertia groups.

`TauCeti.GaloisRep.localModularCyclotomicCharacter_mul_eq_one_of_mem_inertiaGroup` is adapted from
`src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC).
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

namespace TauCeti.GaloisRep

variable {K : Type*} [Field K] {A : ValuationSubring (AlgebraicClosure K)}
  {g : Gal(AlgebraicClosure K/K)}

/-- **Inertia and the roots of unity.** Let `g` lie in the inertia group of `A` and fix the
`m`-th roots of unity, and let `a` be a unit at `A`. Then `g` fixes the `(m a)`-th roots of
unity. -/
theorem localModularCyclotomicCharacter_mul_eq_one_of_mem_inertiaGroup
    (hg : g ∈ A.inertiaGroup Gal(AlgebraicClosure K/K)) {m a : ℕ} [NeZero (m : K)]
    [NeZero ((m * a : ℕ) : K)] (ha : A.valuation (a : AlgebraicClosure K) = 1)
    (hgm : localModularCyclotomicCharacter K m g = 1) :
    localModularCyclotomicCharacter K (m * a) g = 1 := by
  have : NeZero m := .of_neZero_natCast K
  have : NeZero (m * a) := .of_neZero_natCast K
  refine Units.ext <| .symm <| localModularCyclotomicCharacter_unique K (m * a) g fun ζ hζ ↦ ?_
  have hζ' : (ζ : AlgebraicClosure K) ^ (m * a) = 1 := (mem_rootsOfUnity' _ _).mp hζ
  rw [Units.val_one, pow_val_one hζ']
  -- the values `g.toRingEquiv ζ` and `g • ζ` agree by definition
  refine ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_mul_eq_one _ A hg (NeZero.ne _) ha
    (fun η hη ↦ ?_) hζ'
  have h := localModularCyclotomicCharacter_spec K m g (rootsOfUnity.mkOfPowEq η hη).property
  rwa [hgm, Units.val_one, rootsOfUnity.coe_mkOfPowEq, pow_val_one hη] at h

/-- **Inertia above `l` with cyclotomic character `a ≡ 1 mod N`.** Let `g` lie in the inertia group
of a place `A` above the prime `l`, and let its `l`-adic cyclotomic character be an integer
`a ≡ 1 mod N`. Then `g` fixes the `N`-th roots of unity: those of `l`-power order as `a ≡ 1`, those
of order prime to `l` as `g` is inertial. -/
theorem localModularCyclotomicCharacter_eq_one_of_mem_inertiaGroup {l : ℕ} [Fact l.Prime]
    (hA : A.valuation (l : AlgebraicClosure K) < 1)
    (hg : g ∈ A.inertiaGroup Gal(AlgebraicClosure K/K)) {N a : ℕ} [NeZero (N : K)]
    (ha : a ≡ 1 [MOD N]) (hga : (localCyclotomicCharacter l K g : ℤ_[l]) = a) :
    localModularCyclotomicCharacter K N g = 1 := by
  have hl : l.Prime := Fact.out
  have hN0 : N ≠ 0 := (NeZero.of_neZero_natCast K).out
  have hN : l ^ N.factorization l * (N / l ^ N.factorization l) = N :=
    Nat.ordProj_mul_ordCompl_eq_self N l
  have : NeZero ((l ^ N.factorization l : ℕ) : K) := ⟨fun h ↦ NeZero.ne (N : K) (by
    rw [← hN, Nat.cast_mul, h, zero_mul])⟩
  have : NeZero ((l ^ N.factorization l * (N / l ^ N.factorization l) : ℕ) : K) := by rwa [hN]
  -- `N` is `l ^ j` times a number prime to `l`, which is a unit at `A`
  have hunit : A.valuation ((N / l ^ N.factorization l : ℕ) : AlgebraicClosure K) = 1 := by
    rw [A.valuation_natCast_eq_one_iff, (A.ringChar_residueField_eq_iff_valuation_lt_one hl).mpr hA]
    exact Nat.not_dvd_ordCompl hl hN0
  have h := localModularCyclotomicCharacter_mul_eq_one_of_mem_inertiaGroup hg hunit
    (m := l ^ N.factorization l) (Units.ext ?_)
  · exact localModularCyclotomicCharacter_eq_one_of_dvd hN.symm.dvd h
  -- `g` acts on the `l ^ j`-th roots of unity by `a ≡ 1`
  · refine (toZModPow_localCyclotomicCharacter K g).symm.trans ?_
    rw [hga, map_natCast, Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact ha.of_dvd (Nat.ordProj_dvd N l)

end TauCeti.GaloisRep
