/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.ValuationFrobenius
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup
import TauCeti.RingTheory.Valuation.FrobeniusElement

/-!
# Frobenius elements at a place and roots of unity

Let a group `Γ` act on a field `Ω` by ring automorphisms and let `A` be a valuation subring of
`Ω`. A Frobenius element `σ` for `q` at `A` (`ValuationSubring.IsFrob`) raises every `N`-th root
of unity to its `q`-th power when `N` is a unit at `A`, that is prime to the residue
characteristic. So the cyclotomic characters take the value `q` at `σ`, and inertia elements fix
these roots of unity and lie in the kernels of the cyclotomic characters. Being a unit at `A` is
stated as `A.valuation N = 1`, which is `¬ ringChar (ResidueField A) ∣ N` by
`ValuationSubring.valuation_natCast_eq_one_iff`. This reads the results of
`TauCeti/NumberTheory/Cyclotomic/ValuationFrobenius.lean`, stated there for ring automorphisms
satisfying a valuation congruence, at the decomposition and inertia groups of a place.

## Main results

* `ValuationSubring.IsFrob.valuation_toRingEquiv_sub_pow_lt_one`: the valuation congruence
  `v (σ x - x ^ q) < 1` for `v x ≤ 1` of a Frobenius element, for the ring automorphism `σ` of `Ω`
  (the `σ • x` form, `ValuationSubring.IsFrob.valuation_smul_sub_pow_lt_one`, is in
  `TauCeti/RingTheory/Valuation/Ramification/DecompositionGroup.lean`).
* `ValuationSubring.IsFrob.smul_eq_pow_of_pow_eq_one`: `σ • ζ = ζ ^ q` for every `N`-th root of
  unity `ζ`, if `v N = 1`; `ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one` is the
  case of inertia.
* `ValuationSubring.IsFrob.coe_modularCyclotomicCharacter_eq`,
  `ValuationSubring.IsFrob.mem_ker_modularCyclotomicCharacter_iff`,
  `ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup`: `χ_N(σ) = q mod N`, so
  `σ ∈ ker χ_N` iff `q ≡ 1 [MOD N]`, and `χ_N` is trivial on inertia.
* `ValuationSubring.IsFrob.coe_cyclotomicCharacter_eq`,
  `ValuationSubring.cyclotomicCharacter_eq_one_of_mem_inertiaGroup`: `χ_ℓ(σ) = q` for `ℓ` a unit at
  `A`, and `χ_ℓ` is trivial on inertia.

## Provenance

Adapted from `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.mem_ker_cyclotomicCharMod_iff`,
`New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup`, `New.IsFrob.cyclotomicChar_eq` and
`New.cyclotomicChar_eq_one_of_mem_inertiaGroup` in
`grh/src/Lib/ClassField/Places/DecompositionCyclotomic.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated for `ValuationSubring.IsFrob` and proved from
the valuation forms in `ValuationFrobenius.lean`. The congruence
`IsFrob.valuation_toRingEquiv_sub_pow_lt_one` and the root-of-unity statements
`IsFrob.smul_eq_pow_of_pow_eq_one`, `smul_eq_of_mem_inertiaGroup_of_pow_eq_one` are new glue.
-/

public section

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {q : ℕ} {σ : Γ}

/-- **The valuation congruence of a Frobenius element, for the ring automorphism.** The form of
`ValuationSubring.IsFrob.valuation_smul_sub_pow_lt_one` for the ring automorphism
`MulSemiringAction.toRingEquiv Γ Ω σ` of `Ω`, the argument of the cyclotomic characters. -/
theorem IsFrob.valuation_toRingEquiv_sub_pow_lt_one (h : A.IsFrob Γ q σ) (x : Ω)
    (hx : A.valuation x ≤ 1) :
    A.valuation (MulSemiringAction.toRingEquiv Γ Ω σ x - x ^ q) < 1 := by
  simpa using IsFrob.valuation_smul_sub_pow_lt_one Γ A h x hx

/-- **A Frobenius element on roots of unity.** If `σ` is a Frobenius element for `q` at `A` and
`N` is a unit at `A` (`v N = 1`), then `σ • ζ = ζ ^ q` for every `N`-th root of unity `ζ`. -/
theorem IsFrob.smul_eq_pow_of_pow_eq_one (h : A.IsFrob Γ q σ) {N : ℕ} (hN : A.valuation N = 1)
    {ζ : Ω} (hζ : ζ ^ N = 1) : σ • ζ = ζ ^ q := by
  simpa using A.valuation.eq_pow_of_sub_pow_lt_one
    (σ := MulSemiringAction.toRingEquiv Γ Ω σ) hN hζ h.valuation_toRingEquiv_sub_pow_lt_one

/-- **Inertia fixes roots of unity of order prime to the residue characteristic.** An element of
the inertia group of `A` fixes every `N`-th root of unity, if `v N = 1`. -/
theorem smul_eq_of_mem_inertiaGroup_of_pow_eq_one (h : σ ∈ A.inertiaGroup Γ) {N : ℕ}
    (hN : A.valuation N = 1) {ζ : Ω} (hζ : ζ ^ N = 1) : σ • ζ = ζ := by
  simpa using ((A.mem_inertiaGroup_iff Γ).1 h).smul_eq_pow_of_pow_eq_one hN hζ

/-- **The mod `N` cyclotomic character at a Frobenius element.** If `σ` is a Frobenius element for
`q` at `A` and `N` is a unit at `A`, then `χ_N(σ) = q` in `ZMod N`. -/
theorem IsFrob.coe_modularCyclotomicCharacter_eq (h : A.IsFrob Γ q σ) {N : ℕ} [NeZero N]
    (hn : Nat.card (rootsOfUnity N Ω) = N) (hN : A.valuation N = 1) :
    (modularCyclotomicCharacter Ω hn (MulSemiringAction.toRingEquiv Γ Ω σ) : ZMod N) = q :=
  TauCeti.coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one hn hN
    h.valuation_toRingEquiv_sub_pow_lt_one

/-- **The kernel of the mod `N` cyclotomic character at a Frobenius element.** If `σ` is a
Frobenius element for `q` at `A` and `N` is a unit at `A`, then `σ` lies in the kernel of `χ_N`
exactly when `q ≡ 1 [MOD N]`. -/
theorem IsFrob.mem_ker_modularCyclotomicCharacter_iff (h : A.IsFrob Γ q σ) {N : ℕ} [NeZero N]
    (hn : Nat.card (rootsOfUnity N Ω) = N) (hN : A.valuation N = 1) :
    MulSemiringAction.toRingEquiv Γ Ω σ ∈ (modularCyclotomicCharacter Ω hn).ker ↔
      q ≡ 1 [MOD N] :=
  TauCeti.mem_ker_modularCyclotomicCharacter_iff_of_valuation_sub_pow_lt_one hn hN
    h.valuation_toRingEquiv_sub_pow_lt_one

/-- **The mod `N` cyclotomic character is trivial on inertia** when `N` is a unit at `A`. -/
theorem modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup (h : σ ∈ A.inertiaGroup Γ)
    {N : ℕ} [NeZero N] (hn : Nat.card (rootsOfUnity N Ω) = N) (hN : A.valuation N = 1) :
    modularCyclotomicCharacter Ω hn (MulSemiringAction.toRingEquiv Γ Ω σ) = 1 :=
  TauCeti.modularCyclotomicCharacter_eq_one_of_valuation_sub_lt_one hn hN fun x hx ↦ by
    simpa using ((A.mem_inertiaGroup_iff Γ).1 h).valuation_toRingEquiv_sub_pow_lt_one x hx

/-- **The `ℓ`-adic cyclotomic character at a Frobenius element.** If `σ` is a Frobenius element
for `q` at `A` and the prime `ℓ` is a unit at `A`, then `χ_ℓ(σ) = q` in `ℤ_[ℓ]`. -/
theorem IsFrob.coe_cyclotomicCharacter_eq (h : A.IsFrob Γ q σ) {l : ℕ} [Fact l.Prime]
    [∀ i, HasEnoughRootsOfUnity Ω (l ^ i)] (hl : A.valuation l = 1) :
    (cyclotomicCharacter Ω l (MulSemiringAction.toRingEquiv Γ Ω σ) : ℤ_[l]) = q :=
  TauCeti.coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one hl
    h.valuation_toRingEquiv_sub_pow_lt_one

/-- **The `ℓ`-adic cyclotomic character is trivial on inertia** when the prime `ℓ` is a unit at
`A`. -/
theorem cyclotomicCharacter_eq_one_of_mem_inertiaGroup (h : σ ∈ A.inertiaGroup Γ) {l : ℕ}
    [Fact l.Prime] (hl : A.valuation l = 1) :
    cyclotomicCharacter Ω l (MulSemiringAction.toRingEquiv Γ Ω σ) = 1 :=
  TauCeti.cyclotomicCharacter_eq_one_of_valuation_sub_lt_one hl fun x hx ↦ by
    simpa using ((A.mem_inertiaGroup_iff Γ).1 h).valuation_toRingEquiv_sub_pow_lt_one x hx

end ValuationSubring
