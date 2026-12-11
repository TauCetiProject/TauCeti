/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FromU1
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition

/-!
# Auxiliary sets and auxiliary prime data

Let `E` be a CM field, `G_E = Gal(E^alg/E)`, and write `conj v` for the conjugate of a finite place
`v` of `E`. The Selmer bounds for anticyclotomic twists control Selmer groups by allowing
ramification at auxiliary primes of prime norm, each carrying an anticyclotomic character that is
ramified only at it and its conjugate. This file defines the two notions of this bookkeeping.

* An *auxiliary set* for a set `S` of finite places is a finite set `I` of places of prime norm
  with `v ∉ S`, `conj v ∉ S` and `conj v ∉ I` for `v ∈ I`
  (`TauCeti.GaloisRep.IsAuxiliarySet S I`).
* *Auxiliary prime data* at a prime `P`, for an integer `q` and a set `T` of places, are a place
  `Q` of `E^alg` above `P`, a Frobenius element `φ` and a tame generator `γ` at `Q`, and a
  character `χ : G_E → ℤ/q` (written multiplicatively). They satisfy `N P ≡ 1 (mod q)`, `P ∉ T`,
  `conj P ≠ P`, `χ(γ) = 1`, and `χ` comes from `U(1)` for `T` and `{P}`
  (`TauCeti.GaloisRep.IsAuxPrimeData T P q Q φ γ χ`).

A place of `E^alg` above `P` is a maximal ideal `Q` of the integral closure of `𝓞 E` in `E^alg`
lying over `P`; its Frobenius elements and inertia group are
`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime` and `TauCeti.GaloisRep.inertiaGroup`. An element
`γ` of the inertia group at `Q` is a *tame generator* (`TauCeti.GaloisRep.IsTameGeneratorAt`) if,
for every `n` prime to `P`, it multiplies some `n`-th root of a uniformiser of `E` at `P` by a
primitive `n`-th root of unity: then its image generates the tame inertia quotient.

## Main definitions

* `TauCeti.GaloisRep.IsAuxiliarySet S I`: `I` is an auxiliary set for `S`.
* `TauCeti.GaloisRep.IsTameGeneratorAt P Q γ`: `γ` is a tame generator of inertia at `Q`.
* `TauCeti.GaloisRep.IsAuxPrimeData T P q Q φ γ χ`: `(Q, φ, γ, χ)` are auxiliary prime data at `P`
  for `q` relative to `T`.

## Main results

* `TauCeti.GaloisRep.IsAuxiliarySet.subset`, `TauCeti.GaloisRep.IsAuxiliarySet.anti`: an auxiliary
  set stays auxiliary when it shrinks or when `S` shrinks.
* `TauCeti.GaloisRep.IsAuxiliarySet.conjPlace_ne`: the places of an auxiliary set are split.
* `TauCeti.GaloisRep.IsAuxiliarySet.disjoint_image_conjPlace`: an auxiliary set is disjoint from
  its conjugate.
* `TauCeti.GaloisRep.IsAuxPrimeData.anti`: auxiliary prime data relative to `T` are auxiliary prime
  data relative to every subset of `T`.

## Implementation notes

The roadmap takes for `γ` *the* tame generator chosen at `Q`. The predicate
`TauCeti.GaloisRep.IsTameGeneratorAt` records the property of a tame generator that is used, so the
definitions do not depend on a choice. The character `χ` takes values in `Multiplicative (ZMod q)`,
the commutative monoid in which `TauCeti.GaloisRep.IsFromU1` is stated; `χ(γ) = 1 ∈ ℤ/q` reads
`χ γ = Multiplicative.ofAdd 1`.

## Provenance

The notions follow `New.IsAuxiliary`, `New.Selmer.AuxPrimeData` and `New.IsAuxPrimeDataAt` in
`grh/src/New/Congruences/Selmer/AuxiliaryPrimes.lean`, and the tame generator follows
`New.IsPlaceOver.exists_tameGenerator` in `grh/src/Lib/ClassField/Local/ArtinMap.lean`, of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC). **Adapted, not copied**: places of `E^alg` are maximal ideals of
the integral closure of `𝓞 E`, the Frobenius and inertia conditions are Tau Ceti's
`IsArithFrobAtIntegralPrime` and `inertiaGroup`, and the chosen tame generator is replaced by the
predicate `IsTameGeneratorAt`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-! ### Auxiliary sets -/

/-- **Auxiliary sets.** A finite set `I` of finite places of `E` is *auxiliary* for `S` if every
`v ∈ I` has prime norm, `v ∉ S`, `conj v ∉ S` and `conj v ∉ I`. -/
def IsAuxiliarySet (S I : Finset (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ v ∈ I, v ∉ S ∧ (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime ∧ v.conjPlace ∉ I ∧ v.conjPlace ∉ S

namespace IsAuxiliarySet

variable {S S' I I' : Finset (HeightOneSpectrum (𝓞 E))} {v : HeightOneSpectrum (𝓞 E)}

/-- A subset of an auxiliary set is auxiliary. -/
theorem subset (h : IsAuxiliarySet S I) (hI : I' ⊆ I) : IsAuxiliarySet S I' := fun v hv ↦
  have ⟨h₁, h₂, h₃, h₄⟩ := h v (hI hv)
  ⟨h₁, h₂, fun h' ↦ h₃ (hI h'), h₄⟩

/-- An auxiliary set for `S` is auxiliary for every subset of `S`. -/
theorem anti (h : IsAuxiliarySet S I) (hS : S' ⊆ S) : IsAuxiliarySet S' I := fun v hv ↦
  have ⟨h₁, h₂, h₃, h₄⟩ := h v hv
  ⟨fun h' ↦ h₁ (hS h'), h₂, h₃, fun h' ↦ h₄ (hS h')⟩

/-- A place of an auxiliary set is not in `S`. -/
theorem notMem (h : IsAuxiliarySet S I) (hv : v ∈ I) : v ∉ S :=
  (h v hv).1

/-- A place of an auxiliary set has prime norm. -/
theorem prime_card (h : IsAuxiliarySet S I) (hv : v ∈ I) :
    (Nat.card (𝓞 E ⧸ v.asIdeal)).Prime :=
  (h v hv).2.1

/-- The conjugate of a place of an auxiliary set is not in the set. -/
theorem conjPlace_notMem (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ∉ I :=
  (h v hv).2.2.1

/-- The conjugate of a place of an auxiliary set is not in `S`. -/
theorem conjPlace_notMem_left (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ∉ S :=
  (h v hv).2.2.2

/-- The places of an auxiliary set are split: different from their conjugates. -/
theorem conjPlace_ne (h : IsAuxiliarySet S I) (hv : v ∈ I) : v.conjPlace ≠ v :=
  fun h' ↦ h.conjPlace_notMem hv (by rwa [h'])

/-- An auxiliary set is disjoint from its conjugate. -/
theorem disjoint_image_conjPlace [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (h : IsAuxiliarySet S I) :
    Disjoint I (I.image HeightOneSpectrum.conjPlace) := by
  refine Finset.disjoint_left.2 fun v hv hv' ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv'
  exact h.conjPlace_notMem hw hv

/-- The empty set is auxiliary for every `S`. -/
theorem empty (S : Finset (HeightOneSpectrum (𝓞 E))) : IsAuxiliarySet S ∅ := by
  simp [IsAuxiliarySet]

end IsAuxiliarySet

/-! ### Tame generators and auxiliary prime data -/

/-- **Tame generators of inertia.** For a finite place `P` of a number field `F` and an ideal `Q`
of the integral closure of `𝓞 F` in `F^alg`, `γ ∈ G_F` is a *tame generator* at `Q` if it lies in
the inertia group of `Q` and, for every `n` prime to `P`, there are a uniformiser `π` of `F` at `P`
and an `n`-th root `y` of `π` such that `γ y / y` is a primitive `n`-th root of unity. -/
def IsTameGeneratorAt {F : Type*} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F))
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (γ : Field.absoluteGaloisGroup F) :
    Prop :=
  γ ∈ inertiaGroup F Q ∧ ∀ n : ℕ, (n : 𝓞 F) ∉ P.asIdeal → ∃ π : 𝓞 F,
    P.intValuation π = WithZero.exp (-1) ∧ ∃ y : AlgebraicClosure F,
      y ^ n = algebraMap (𝓞 F) (AlgebraicClosure F) π ∧ IsPrimitiveRoot
        (DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) γ y / y) n

/-- **Auxiliary prime data.** For a set `T` of finite places of `E`, a finite place `P` and
`q : ℕ`, the place `Q` of `E^alg`, the elements `φ`, `γ ∈ G_E` and the character
`χ : G_E → ℤ/q` are *auxiliary prime data at `P` for `q` relative to `T`* if `χ` comes from `U(1)`
for `T` and `{P}`, `N P ≡ 1 (mod q)`, `Q` is a maximal ideal over `P`, `φ` is an arithmetic
Frobenius element at `Q`, `γ` is a tame generator at `Q` with `χ(γ) = 1 ∈ ℤ/q`, `P ∉ T`, and
`conj P ≠ P`. -/
structure IsAuxPrimeData (T : Set (HeightOneSpectrum (𝓞 E))) (P : HeightOneSpectrum (𝓞 E))
    (q : ℕ) (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
    (φ γ : Field.absoluteGaloisGroup E)
    (χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)) : Prop
    extends IsFromU1 T {P} χ where
  /-- The norm of `P` is `≡ 1 (mod q)`. -/
  card_modEq : Nat.card (𝓞 E ⧸ P.asIdeal) ≡ 1 [MOD q]
  /-- `Q` is a maximal ideal. -/
  isMaximal : Q.IsMaximal
  /-- `Q` lies over `P`. -/
  liesOver : Q.LiesOver P.asIdeal
  /-- `φ` is an arithmetic Frobenius element at `Q`. -/
  isArithFrob : IsArithFrobAtIntegralPrime φ Q
  /-- `γ` is a tame generator at `Q`. -/
  isTameGenerator : IsTameGeneratorAt P Q γ
  /-- `χ(γ) = 1 ∈ ℤ/q`. -/
  apply_tameGenerator : χ γ = Multiplicative.ofAdd 1
  /-- `P ∉ T`. -/
  notMem : P ∉ T
  /-- `P` is split: `conj P ≠ P`. -/
  conjPlace_ne : P.conjPlace ≠ P

namespace IsAuxPrimeData

variable {T T' : Set (HeightOneSpectrum (𝓞 E))} {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
  {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} {φ γ : Field.absoluteGaloisGroup E}
  {χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)}

/-- Auxiliary prime data relative to `T` are auxiliary prime data relative to every `T' ⊆ T`. -/
theorem anti (h : IsAuxPrimeData T P q Q φ γ χ) (hT : T' ⊆ T) :
    IsAuxPrimeData T' P q Q φ γ χ where
  toIsFromU1 := h.toIsFromU1.anti_left hT
  card_modEq := h.card_modEq
  isMaximal := h.isMaximal
  liesOver := h.liesOver
  isArithFrob := h.isArithFrob
  isTameGenerator := h.isTameGenerator
  apply_tameGenerator := h.apply_tameGenerator
  notMem := fun h' ↦ h.notMem (hT h')
  conjPlace_ne := h.conjPlace_ne

/-- The tame generator of auxiliary prime data lies in the inertia group at `Q`. -/
theorem mem_inertiaGroup (h : IsAuxPrimeData T P q Q φ γ χ) : γ ∈ inertiaGroup E Q :=
  h.isTameGenerator.1

end IsAuxPrimeData

end TauCeti.GaloisRep
