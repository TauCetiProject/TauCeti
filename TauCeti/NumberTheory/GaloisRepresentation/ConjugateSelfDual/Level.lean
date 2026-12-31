/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.LocalConditions
public import TauCeti.RepresentationTheory.OfGL

/-!
# Conjugate self-dual representations of a level

Let `E` be a field with normal algebraically closed extension `Ω`, `ℓ` a prime,
`ι : ℂ ≃+* ℚ_ℓᵃˡᵍ`, `c` an automorphism of `Gal(Ω/E)` (such as conjugation by a lift of complex
conjugation), and `χ : Gal(Ω/E) →* ℚ_ℓᵃˡᵍ` a character (such as the inverse `ℓ`-adic cyclotomic
character). Given a set `M` of finite places of `E` (typically the places above the level primes
`p₀, p₁`), a level `S` (a set of finite places), a twist `t : ℕ`, and a family `J` of multisets of
Hodge–Tate jumps:

* `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel`: a representation `R : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` is
  conjugate self-dual of level `S` if it is conjugate self-dual with twist `t`
  (`TauCeti.ConjSelfDual.IsConjSelfDual`) and, at every finite place `v` outside `S` or dividing
  `ℓ` or in `M`, and every place `A` of `Ω` lying over `v`, `R` is of finite type at `A`, has
  jumps `J` at `A`, and is good at `A` whenever `v ∉ M`.

## Main definitions

* `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel`: conjugate self-dual representation of level `S`.

## Main results

* `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.isFiniteTypeAt`,
  `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.hasJumpsAt`,
  `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.isGoodAt`,
  `TauCeti.ConjSelfDual.IsConjSelfDualOfLevel.mono_level`: accessors and monotonicity in the level.

## Provenance

Adapted from `New.Selmer.IsConjSelfDualOfLevel` in
`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
with Tau Ceti's `TauCeti.ConjSelfDual.IsConjSelfDual`, `TauCeti.GaloisRep.IsFiniteTypeAt`,
`TauCeti.GaloisRep.IsGoodAt`, and `TauCeti.GaloisRep.HasJumpsAt`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl

namespace TauCeti.ConjSelfDual

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
  [Normal E Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {m : Type*} [Fintype m] [DecidableEq m]

/-- A representation `R : Gal(Ω/E) →* M_m(ℚ_ℓᵃˡᵍ)` is **conjugate self-dual of level `S`** (with
twist `t`, jumps `J`, and allowed ramification set `M`) if it satisfies `IsConjSelfDual c χ t R`
and, at every finite place `v` outside `S` or dividing `ℓ` or in `M`, and every place `A` of `Ω`
over `v`, `R` is of finite type at `A`, has jumps `J` at `A`, and is good at `A` when `v ∉ M`. -/
structure IsConjSelfDualOfLevel
    (c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)) (χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ)
    (ι : ℂ ≃+* PadicAlgCl ℓ) (M : Set (HeightOneSpectrum (𝓞 E)))
    (t : ℕ) (J : (E →+* ℂ) → Multiset ℤ) (S : Set (HeightOneSpectrum (𝓞 E)))
    (R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)) : Prop extends IsConjSelfDual c χ t R where
  /-- Local conditions at every finite place outside `S` or dividing `ℓ` or in `M`. -/
  local_conditions :
    ∀ v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M),
      ∀ ⦃A : ValuationSubring Ω⦄, A.LiesOver v →
        GaloisRep.IsFiniteTypeAt E (Representation.ofGL R.toHomUnits) A ∧
        GaloisRep.HasJumpsAt E (Representation.ofGL R.toHomUnits) A ι J ∧
        (v ∉ M → GaloisRep.IsGoodAt E (Representation.ofGL R.toHomUnits) A)

namespace IsConjSelfDualOfLevel

variable {c : (Ω ≃ₐ[E] Ω) ≃* (Ω ≃ₐ[E] Ω)} {χ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ}
  {ι : ℂ ≃+* PadicAlgCl ℓ} {M : Set (HeightOneSpectrum (𝓞 E))}
  {t : ℕ} {J : (E →+* ℂ) → Multiset ℤ} {S S' : Set (HeightOneSpectrum (𝓞 E))}
  {R : (Ω ≃ₐ[E] Ω) →* Matrix m m (PadicAlgCl ℓ)}

/-- `R` is of finite type at every place `A` over `v ∉ S \ ({v ∣ ℓ} ∪ M)`. -/
theorem isFiniteTypeAt (h : IsConjSelfDualOfLevel c χ ι M t J S R)
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M))
    {A : ValuationSubring Ω} (hA : A.LiesOver v) :
    GaloisRep.IsFiniteTypeAt E (Representation.ofGL R.toHomUnits) A :=
  (h.local_conditions v hv hA).1

/-- `R` has jumps `J` at every place `A` over `v ∉ S \ ({v ∣ ℓ} ∪ M)`. -/
theorem hasJumpsAt (h : IsConjSelfDualOfLevel c χ ι M t J S R)
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M))
    {A : ValuationSubring Ω} (hA : A.LiesOver v) :
    GaloisRep.HasJumpsAt E (Representation.ofGL R.toHomUnits) A ι J :=
  (h.local_conditions v hv hA).2.1

/-- `R` is good at every place `A` over `v ∉ S \ ({v ∣ ℓ} ∪ M)` with `v ∉ M`. -/
theorem isGoodAt (h : IsConjSelfDualOfLevel c χ ι M t J S R)
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ S \ ({v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ M))
    (hvM : v ∉ M) {A : ValuationSubring Ω} (hA : A.LiesOver v) :
    GaloisRep.IsGoodAt E (Representation.ofGL R.toHomUnits) A :=
  (h.local_conditions v hv hA).2.2 hvM

/-- Enlarging the level `S` preserves `IsConjSelfDualOfLevel`. -/
theorem mono_level (h : IsConjSelfDualOfLevel c χ ι M t J S R) (hSS' : S ⊆ S') :
    IsConjSelfDualOfLevel c χ ι M t J S' R where
  toIsConjSelfDual := h.toIsConjSelfDual
  local_conditions v hv _ hA :=
    h.local_conditions v (fun hmem ↦ hv ⟨hSS' hmem.1, hmem.2⟩) hA

end IsConjSelfDualOfLevel

end TauCeti.ConjSelfDual
