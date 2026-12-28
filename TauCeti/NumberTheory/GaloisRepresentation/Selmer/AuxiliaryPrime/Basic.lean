/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FromU1
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

/-!
# Auxiliary sets and auxiliary prime data

Let `E` be a CM field, `G_E = Gal(E^alg/E)`, and write `conj v` for the conjugate of a finite place
`v` of `E`. Selmer groups of anticyclotomic twists can be bounded by allowing ramification at
auxiliary primes of prime norm, each carrying an anticyclotomic character that is ramified only at
it and its conjugate. This file defines the two notions of this bookkeeping.

* An *auxiliary set* for a set `S` of finite places is a finite set `I` of places of prime norm
  with `v ∉ S`, `conj v ∉ S` and `conj v ∉ I` for `v ∈ I`
  (`TauCeti.GaloisRep.IsAuxiliarySet S I`).
* *Auxiliary prime data* at a prime `P`, for an integer `q` and a set `T` of places, are a place
  `Q` of `E^alg` above `P`, a Frobenius element `φ` and a tame generator `γ` at `Q`, and a
  character `χ : G_E → ℤ/q` (written multiplicatively). They satisfy `N P ≡ 1 (mod q)`, `P ∉ T`,
  `conj P ≠ P`, `χ(γ) = 1`, and `χ` comes from `U(1)` for `T` and `{P}`
  (`TauCeti.GaloisRep.IsAuxPrimeData T P q Q φ γ χ`).

A place of `E^alg` above `P` is a prime ideal `Q` of the integral closure of `𝓞 E` in `E^alg`
lying over `P`; its Frobenius elements and inertia group are
`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` and `TauCeti.GaloisRep.inertiaGroup`. A tame
generator at `Q` is `ValuationSubring.IsTameGeneratorAt` at the valuation subring
`Q.valuationSubringAtPrime (AlgebraicClosure E)` above `P`.

## Main definitions

* `TauCeti.GaloisRep.IsAuxiliarySet S I`: `I` is an auxiliary set for `S`;
  `TauCeti.GaloisRep.isAuxiliarySet_iff` unfolds it.
* `TauCeti.GaloisRep.IsAuxPrimeData T P q Q φ γ χ`: `(Q, φ, γ, χ)` are auxiliary prime data at `P`
  for `q` relative to `T`.

## Main results

* `TauCeti.GaloisRep.IsAuxiliarySet.subset`, `TauCeti.GaloisRep.IsAuxiliarySet.anti_left`: an
  auxiliary set stays auxiliary when it shrinks or when `S` shrinks.
* `TauCeti.GaloisRep.IsAuxiliarySet.insert`: adding a split place `v` of prime norm, with `v` and
  `conj v` outside `S` and `conj v` outside the set, keeps a set auxiliary.
* `TauCeti.GaloisRep.IsAuxiliarySet.conjPlace_ne`: the places of an auxiliary set are split.
* `TauCeti.GaloisRep.IsAuxiliarySet.disjoint_image_conjPlace`: an auxiliary set is disjoint from
  its conjugate.
* `TauCeti.GaloisRep.IsAuxPrimeData.anti`: auxiliary prime data relative to `T` are auxiliary prime
  data relative to every subset of `T`.
* `TauCeti.GaloisRep.IsAuxPrimeData.mem_inertiaGroup`: the tame generator lies in the inertia
  group at `Q`.

## Implementation notes

`γ` is any tame generator at `Q`, not a chosen one, so the definitions do not depend on a choice.
That `Q` is prime is an instance argument, as `Q.valuationSubringAtPrime` needs it; `Q` is then
maximal, since it lies over the maximal ideal `P` in an integral extension.

The character takes values in `Multiplicative (ZMod q)`, the commutative monoid in which
`TauCeti.GaloisRep.IsFromU1` is stated; `χ(γ) = 1 ∈ ℤ/q` reads `χ γ = Multiplicative.ofAdd 1`.

If `conj P ∈ T`, a character that comes from `U(1)` for `T` and `{P}` is unramified at `P`, so
`χ(γ) = 0` and auxiliary prime data exist only for `q = 1`. They are meant for sets `T` with
`P, conj P ∉ T`.

## Provenance

The notions follow `New.IsAuxiliary`, `New.Selmer.AuxPrimeData` and `New.IsAuxPrimeDataAt` in
`grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean`, of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC). **Adapted, not copied**: places of `E^alg` are prime ideals of
the integral closure of `𝓞 E`, the Frobenius condition is Tau Ceti's
`IsArithFrobAtIntegralPrime`, and the chosen tame generator is replaced by the predicate
`ValuationSubring.IsTameGeneratorAt`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-! ### Auxiliary sets -/

/-- **Auxiliary sets.** A finite set `I` of finite places of `E` is *auxiliary* for `S` if every
`v ∈ I` has prime norm, `v ∉ S`, `conj v ∉ S` and `conj v ∉ I`. -/
def IsAuxiliarySet (S : Set (HeightOneSpectrum (𝓞 E))) (I : Finset (HeightOneSpectrum (𝓞 E))) :
    Prop :=
  ∀ v ∈ I, v ∉ S ∧ (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime ∧ v.conjPlace ∉ I ∧ v.conjPlace ∉ S

/-- The defining property of an auxiliary set, as a rewrite rule. -/
theorem isAuxiliarySet_iff {S : Set (HeightOneSpectrum (𝓞 E))}
    {I : Finset (HeightOneSpectrum (𝓞 E))} : IsAuxiliarySet S I ↔
    ∀ v ∈ I, v ∉ S ∧ (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime ∧ v.conjPlace ∉ I ∧ v.conjPlace ∉ S :=
  Iff.rfl

namespace IsAuxiliarySet

variable {S S' : Set (HeightOneSpectrum (𝓞 E))} {I I' : Finset (HeightOneSpectrum (𝓞 E))}
  {v : HeightOneSpectrum (𝓞 E)}

/-- A subset of an auxiliary set is auxiliary. -/
theorem subset (h : IsAuxiliarySet S I) (hI : I' ⊆ I) : IsAuxiliarySet S I' := fun v hv ↦
  have ⟨h₁, h₂, h₃, h₄⟩ := h v (hI hv)
  ⟨h₁, h₂, fun h' ↦ h₃ (hI h'), h₄⟩

/-- An auxiliary set for `S` is auxiliary for every subset of `S`. -/
theorem anti_left (h : IsAuxiliarySet S I) (hS : S' ⊆ S) : IsAuxiliarySet S' I := fun v hv ↦
  have ⟨h₁, h₂, h₃, h₄⟩ := h v hv
  ⟨fun h' ↦ h₁ (hS h'), h₂, h₃, fun h' ↦ h₄ (hS h')⟩

/-- A place of an auxiliary set is not in `S`. -/
theorem notMem_left (h : IsAuxiliarySet S I) (hv : v ∈ I) : v ∉ S :=
  (h v hv).1

/-- A place of an auxiliary set has prime norm. -/
theorem prime_card (h : IsAuxiliarySet S I) (hv : v ∈ I) :
    (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime :=
  (h v hv).2.1

/-- The conjugate of a place of an auxiliary set is not in the set. -/
theorem conjPlace_notMem_self (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ∉ I :=
  (h v hv).2.2.1

/-- The conjugate of a place of an auxiliary set is not in `S`. -/
theorem conjPlace_notMem_left (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ∉ S :=
  (h v hv).2.2.2

/-- The places of an auxiliary set are split: different from their conjugates. -/
theorem conjPlace_ne (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ≠ v :=
  fun h' ↦ h.conjPlace_notMem_self hv (by rwa [h'])

/-- An auxiliary set is disjoint from its conjugate. -/
theorem disjoint_image_conjPlace [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (h : IsAuxiliarySet S I) :
    Disjoint I (I.image HeightOneSpectrum.conjPlace) := by
  refine Finset.disjoint_left.2 fun v hv hv' ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
  exact h.conjPlace_notMem_self hw hv

/-- **Adding a place to an auxiliary set.** `insert v I` is auxiliary for `S` if `I` is, `v` has
prime norm, `v` and `conj v` are not in `S`, `v` is split, and `conj v ∉ I`. -/
theorem insert [DecidableEq (HeightOneSpectrum (𝓞 E))] (h : IsAuxiliarySet S I) (hvS : v ∉ S)
    (hprime : (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime) (hcS : v.conjPlace ∉ S)
    (hcv : v.conjPlace ≠ v) (hcI : v.conjPlace ∉ I) :
    IsAuxiliarySet S (insert v I) := by
  intro w hw
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact ⟨hvS, hprime, by simp [hcv, hcI], hcS⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h w hw
    have hwv : w.conjPlace ≠ v := by
      rintro rfl
      exact hcI (by rwa [w.conjPlace_conjPlace])
    exact ⟨h₁, h₂, by simp [hwv, h₃], h₄⟩

/-- The empty set is auxiliary for every `S`. -/
@[simp]
theorem empty (S : Set (HeightOneSpectrum (𝓞 E))) : IsAuxiliarySet S ∅ := by
  simp [IsAuxiliarySet]

end IsAuxiliarySet

/-! ### Auxiliary prime data -/

/-- **Auxiliary prime data.** For a set `T` of finite places of `E`, a finite place `P` and
`q : ℕ`, the place `Q` of `E^alg`, the elements `φ`, `γ ∈ G_E` and the character
`χ : G_E → ℤ/q` are *auxiliary prime data at `P` for `q` relative to `T`* if `χ` comes from `U(1)`
for `T` and `{P}`, `N P ≡ 1 (mod q)`, `Q` is a prime ideal over `P`, `φ` is an arithmetic
Frobenius element at `Q`, `γ` is a tame generator at `Q` with `χ(γ) = 1 ∈ ℤ/q`, `P ∉ T`, and
`conj P ≠ P`. -/
structure IsAuxPrimeData (T : Set (HeightOneSpectrum (𝓞 E))) (P : HeightOneSpectrum (𝓞 E))
    (q : ℕ) (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime]
    (φ γ : Field.absoluteGaloisGroup E)
    (χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)) : Prop
    extends IsFromU1 T {P} χ where
  /-- The norm of `P` is `≡ 1 (mod q)`. -/
  card_modEq : Nat.card (𝓞 E ⧸ P.asIdeal) ≡ 1 [MOD q]
  /-- `Q` lies over `P`. -/
  liesOver : Q.LiesOver P.asIdeal
  /-- `φ` is an arithmetic Frobenius element at `Q`. -/
  isArithFrob : IsArithFrobAtIntegralPrime φ Q
  /-- `γ` is a tame generator at `Q`. -/
  isTameGenerator :
    (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ
  /-- `χ(γ) = 1 ∈ ℤ/q`. -/
  apply_tameGenerator : χ γ = Multiplicative.ofAdd 1
  /-- `P ∉ T`. -/
  notMem : P ∉ T
  /-- `P` is split: `conj P ≠ P`. -/
  conjPlace_ne : P.conjPlace ≠ P

namespace IsAuxPrimeData

variable {T T' : Set (HeightOneSpectrum (𝓞 E))} {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
  {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
  {φ γ : Field.absoluteGaloisGroup E}
  {χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)}

/-- Auxiliary prime data relative to `T` are auxiliary prime data relative to every `T' ⊆ T`. -/
theorem anti (h : IsAuxPrimeData T P q Q φ γ χ) (hT : T' ⊆ T) :
    IsAuxPrimeData T' P q Q φ γ χ where
  toIsFromU1 := h.toIsFromU1.anti_left hT
  card_modEq := h.card_modEq
  liesOver := h.liesOver
  isArithFrob := h.isArithFrob
  isTameGenerator := h.isTameGenerator
  apply_tameGenerator := h.apply_tameGenerator
  notMem := fun h' ↦ h.notMem (hT h')
  conjPlace_ne := h.conjPlace_ne

/-- The tame generator of auxiliary prime data lies in the inertia group at `Q`. -/
theorem mem_inertiaGroup (h : IsAuxPrimeData T P q Q φ γ χ) : γ ∈ inertiaGroup E Q :=
  (inertiaGroup_eq_map_inertiaSubgroup Q).symm ▸ h.isTameGenerator.mem_inertia

end IsAuxPrimeData

end TauCeti.GaloisRep
