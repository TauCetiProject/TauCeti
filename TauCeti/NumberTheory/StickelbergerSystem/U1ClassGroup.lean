/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FromU1.ClassGroup
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above.Basic
public import TauCeti.NumberTheory.StickelbergerSystem

/-!
# Stickelberger systems on the norm-one class groups of a CM field

Let `E` be a CM field, `G_E = Gal(E^alg/E)`, `S₀` and `T` sets of finite places of `E` and
`g₀ ∈ G_E`. A *Stickelberger system* for `(S₀, g₀)`, with characters for `Q` taken relative to `T`
(`TauCeti.GaloisRep.IsU1StickelbergerSystem O T S₀ g₀ ϑ exps Θ`), consists of a continuous
twisting character `ϑ : G_E → Kˣ`, unramified outside `S₀` (trivial on
`TauCeti.GaloisRep.inertiaAbove E E^alg S₀ᶜ`), with `ϑ(g₀) ≠ 1`, a list `exps = (ε₁, …, ε_r)` of
integers, and for every finite set `Q` of finite places an element `Θ_Q ∈ O[Cl_Q]` of the group
ring of the norm-one class group `Cl_Q` (`TauCeti.GlobalNumberFields.U1ClassGroup`), such that
`1(Θ_∅) ≠ 0` and the norm relation holds:

`ψ(Θ_{Q ∪ {P}}) = ψ(Θ_Q) · Eul(ϑ(φ) ψ(φ), N P)`

whenever `P ∉ Q`, `Q ∪ {P}` is an auxiliary set for `S₀` (`TauCeti.GaloisRep.IsAuxiliarySet`),
`ψ : G_E → K` comes from `U(1)` for `T` and `Q` (`TauCeti.GaloisRep.IsFromU1 T Q ψ`), and `φ` is an
arithmetic Frobenius element above `P` (`TauCeti.GaloisRep.frobeniusSet {P}`). Here
`Eul(a, q) = ∏_i ∏_{δ = ±1} (1 - a^δ q^{-ε_i})` is `TauCeti.symmetricEulerFactor`, and `ψ(Θ)` is
`Σ_c a_c ψ(g_c)` for `Θ = Σ_c a_c [c]`, read through the chosen lifts `g_c = galoisLift Q c`; by
`TauCeti.GaloisRep.IsFromU1.evalMonoidAlgebra_eq_of_isGaloisLift` it does not depend on that
choice. In the application `T` is the set of places above a prime `ℓ`, and `O ⊆ K` are the
integral elements of an algebraic closure of `ℚ_ℓ` and that closure.

Besides the conditions on `ϑ`, this is the abstract `TauCeti.IsStickelbergerSystem` for the
groups `Cl_Q`, auxiliary sets, the characters that come from `U(1)`, absolute norms and Frobenius
sets; its norm relations here need no side conditions.

## Main definitions

* `TauCeti.GaloisRep.IsU1StickelbergerSystem`: Stickelberger systems for `(S₀, g₀)`.

## Main results

* `TauCeti.GaloisRep.IsU1StickelbergerSystem.evalMonoidAlgebra_element_union`: the norm relation
  for several places, `ψ(Θ_{Q ∪ I}) = ψ(Θ_Q) · ∏_{v ∈ I} Eul(ϑ(φ_v) ψ(φ_v), N v)` for `I`
  disjoint from `Q` with `Q ∪ I` auxiliary for `S₀`.
* `TauCeti.GaloisRep.IsU1StickelbergerSystem.evalMonoidAlgebra_element_singleton`: the norm
  relation at one place for the trivial character, `1(Θ_{P₀}) = 1(Θ_∅) · Eul(ϑ(φ), N P₀)`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/Selmer/StickelbergerSystems.lean`: `New.Selmer.StickelbergerSystem` and
`New.Selmer.StickelbergerSystem.groupRingEval_element_union`. There the coefficients are fixed to
the integral elements of `PadicAlgCl ℓ` and the characters for `Q` are relative to the places
above `ℓ`; here they are a general algebra `O → K` and a general set `T`.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (HeightOneSpectrum (𝓞 E))]

/-- **Stickelberger systems of a CM field.** The twisting character `ϑ : G_E → Kˣ`, the exponents
`exps` and the elements `Θ_Q ∈ O[Cl_Q]`, for the finite sets `Q` of finite places of `E`, form a
Stickelberger system for `(S₀, g₀)`, with characters for `Q` relative to `T`, if `ϑ` is continuous
and unramified outside `S₀`, `ϑ(g₀) ≠ 1`, `1(Θ_∅) ≠ 0`, and
`ψ(Θ_{Q ∪ {P}}) = ψ(Θ_Q) · Eul(ϑ(φ) ψ(φ), N P)` whenever `P ∉ Q`, `Q ∪ {P}` is auxiliary for `S₀`,
`ψ : G_E → K` comes from `U(1)` for `T` and `Q`, and `φ` is an arithmetic Frobenius element above
`P`. Values at group-ring elements are read through `galoisLift`. -/
structure IsU1StickelbergerSystem (O : Type*) {K : Type*} [CommSemiring O] [Field K] [Algebra O K]
    [TopologicalSpace K] (T S₀ : Set (HeightOneSpectrum (𝓞 E))) (g₀ : Field.absoluteGaloisGroup E)
    (twistChar : Field.absoluteGaloisGroup E →* Kˣ) (exponents : List ℤ)
    (element : ∀ Q : Finset (HeightOneSpectrum (𝓞 E)),
      MonoidAlgebra O (U1ClassGroup (Q : Set (HeightOneSpectrum (𝓞 E))))) : Prop where
  /-- The twisting character `ϑ` is continuous. -/
  continuous_twistChar : Continuous twistChar
  /-- The twisting character `ϑ` is unramified outside `S₀`: it is trivial on the inertia groups
  above the places outside `S₀`. -/
  twistChar_eq_one_of_mem_inertiaAbove :
    ∀ g ∈ inertiaAbove E (AlgebraicClosure E) S₀ᶜ, twistChar g = 1
  /-- The elements form a Stickelberger system for the groups `Cl_Q`: `ϑ(g₀) ≠ 1`, `1(Θ_∅) ≠ 0`
  and the norm relations. -/
  isStickelbergerSystem : IsStickelbergerSystem O
    (fun Q ↦ U1ClassGroup (Q : Set (HeightOneSpectrum (𝓞 E))))
    (fun Q ↦ galoisLift (Q : Set (HeightOneSpectrum (𝓞 E)))) (IsAuxiliarySet S₀)
    (fun Q ψ ↦ IsFromU1 T Q ψ)
    (fun P ↦ (Nat.card (𝓞 E ⧸ P.asIdeal) : K)) (fun P φ ↦ φ ∈ frobeniusSet {P}) g₀ twistChar
    exponents element

namespace IsU1StickelbergerSystem

variable {O K : Type*} [CommSemiring O] [Field K] [Algebra O K] [TopologicalSpace K]
  {T S₀ : Set (HeightOneSpectrum (𝓞 E))} {g₀ : Field.absoluteGaloisGroup E}
  {twistChar : Field.absoluteGaloisGroup E →* Kˣ} {exponents : List ℤ}
  {element : ∀ Q : Finset (HeightOneSpectrum (𝓞 E)),
    MonoidAlgebra O (U1ClassGroup (Q : Set (HeightOneSpectrum (𝓞 E))))}

/-- **The norm relation for several places.** For a Stickelberger system, finite sets `Q`, `I` of
finite places with `Q ∪ I` auxiliary for `S₀` and `I` disjoint from `Q`, a character `ψ` that comes
from `U(1)` for `T` and `Q`, and arithmetic Frobenius elements `φ_v` above the places `v ∈ I`,
`ψ(Θ_{Q ∪ I}) = ψ(Θ_Q) · ∏_{v ∈ I} Eul(ϑ(φ_v) ψ(φ_v), N v)`. -/
theorem evalMonoidAlgebra_element_union
    (h : IsU1StickelbergerSystem O T S₀ g₀ twistChar exponents element)
    {Q I : Finset (HeightOneSpectrum (𝓞 E))} (hdisj : Disjoint Q I)
    (haux : IsAuxiliarySet S₀ (Q ∪ I)) {ψ : Field.absoluteGaloisGroup E →* K}
    (hψ : IsFromU1 T Q ψ) {φ : HeightOneSpectrum (𝓞 E) → Field.absoluteGaloisGroup E}
    (hφ : ∀ v ∈ I, φ v ∈ frobeniusSet {v}) :
    evalMonoidAlgebra (galoisLift _) ψ (element (Q ∪ I)) =
      evalMonoidAlgebra (galoisLift _) ψ (element Q) *
        ∏ v ∈ I, symmetricEulerFactor exponents ((twistChar (φ v) : K) * ψ (φ v))
          (Nat.card (𝓞 E ⧸ v.asIdeal)) :=
  h.isStickelbergerSystem.evalMonoidAlgebra_element_union (fun hAB hB ↦ hB.subset hAB)
    (fun hAB hA ↦ hA.mono_right (Finset.coe_subset.2 hAB)) hdisj haux hψ hφ

/-- **The norm relation at one place for the trivial character.** For a Stickelberger system, a
place `P₀` with `{P₀}` auxiliary for `S₀` and an arithmetic Frobenius element `φ` above `P₀`,
`1(Θ_{P₀}) = 1(Θ_∅) · Eul(ϑ(φ), N P₀)`. -/
theorem evalMonoidAlgebra_element_singleton
    (h : IsU1StickelbergerSystem O T S₀ g₀ twistChar exponents element)
    {P₀ : HeightOneSpectrum (𝓞 E)} (haux : IsAuxiliarySet S₀ {P₀})
    {φ : Field.absoluteGaloisGroup E} (hφ : φ ∈ frobeniusSet {P₀}) :
    evalMonoidAlgebra (galoisLift _) (1 : Field.absoluteGaloisGroup E →* K) (element {P₀}) =
      evalMonoidAlgebra (galoisLift _) (1 : Field.absoluteGaloisGroup E →* K) (element ∅) *
        symmetricEulerFactor exponents (twistChar φ : K) (Nat.card (𝓞 E ⧸ P₀.asIdeal)) :=
  h.isStickelbergerSystem.evalMonoidAlgebra_element_singleton haux (IsFromU1.one _ _) hφ

end IsU1StickelbergerSystem

end TauCeti.GaloisRep
