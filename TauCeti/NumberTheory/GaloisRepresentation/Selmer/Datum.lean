/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RepresentationTheory.CharacterModule.CongruenceTerm
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic

/-!
# Selmer data

Let `E` be a number field inside a field `Ω`, `G_E = Gal(Ω/E)` the group `Ω ≃ₐ[E] Ω` with the
Krull topology, and `O` a discrete valuation ring. A lattice `T = Oⁿ` with an action
`ρ : G_E →* Mₙ(O)` has, for `a ≠ 0` in `O` and `W = (O ⧸ a)ⁿ`:

* the global term `MonoidHom.congruenceTerm ρ χ c`, for a character `χ` (the cyclotomic character
  in the application) and an endomorphism `c` of `G_E` (conjugation by complex conjugation);
* the local term `TauCeti.GaloisRep.localTerm ρ B` at a place `B` of `Ω`: the supremum over
  `a ≠ 0` of the excess of the length of the restrictions to the decomposition group of `B` of
  the locally constant cocycles `G_E → W` (`TauCeti.GaloisRep.localCocycles`) over the length of
  `W`;
* the first-prime term `TauCeti.GaloisRep.firstPrimeTerm ρ c g₀`, the sum of the valuations of
  `det(ρ g - 1)` at `g = g₀` and `g = (c g₀)⁻¹`.

A **Selmer datum** (`TauCeti.GaloisRep.SelmerDatum`) bundles such a `ρ`, locally constant modulo
every `a ≠ 0`, with a finite set `S` of places containing those above `ℓ` outside which `ρ` is
unramified, a place `B_w` of `Ω` over each `w ∈ S`, finitely generated modules `Z_w` of maps from
the decomposition group at `B_w` to `T` containing the coboundaries, for `w ∣ ℓ`, with
`∑_{w ∣ ℓ} (rk Z_w) ≤ (#{w ∣ ℓ} + #{places at infinity}) · n`, finite global and local terms, and
an element `γ_*` inertial at a place of `S` prime to `ℓ` such that `γ_*` and `(c γ_*)⁻¹` act by
a scalar `ζ_*` with `ζ_*² - 1` a unit. Its number `β` (`TauCeti.GaloisRep.SelmerDatum.β`) is the
sum of the global term and the local terms.

## Main definitions

* `TauCeti.GaloisRep.localCocycles`: restrictions of the locally constant cocycles to a
  decomposition group.
* `TauCeti.GaloisRep.localTerm`, `TauCeti.GaloisRep.placeTerms`,
  `TauCeti.GaloisRep.firstPrimeTerm`: the local terms.
* `TauCeti.GaloisRep.SelmerDatum`: a Selmer datum.
* `TauCeti.GaloisRep.SelmerDatum.β`: the global term plus the local terms.

## Main results

* `TauCeti.GaloisRep.SelmerDatum.β_ne_top`: `β` is finite.
* `TauCeti.GaloisRep.SelmerDatum.isUnit_ζ_sub_one`: `ζ_* - 1` is a unit.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/SelmerData.lean`:
`New.Selmer.SelmerDatum`, `New.Selmer.localTerm`, `New.Selmer.placeTerms`,
`New.Selmer.firstPrimeTerms`, `New.Selmer.SelmerDatum.β`, `New.Selmer.SelmerDatum.β_ne_top` and
`New.Selmer.SelmerDatum.isUnit_ζ_sub_one`, and
`src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean`: `New.Selmer.localCocycles`. There
`Ω` is a fixed algebraic closure of `ℚ`, the place over `v` is a chosen one, the cyclotomic
character and complex conjugation are fixed, and local constancy is asked modulo powers of `ℓ`;
here `Ω`, the places `B_w`, the character `χ` and the endomorphism `c` are parameters, and local
constancy is asked modulo every nonzero `a`.
-/

@[expose] public section

open IsDedekindDomain NumberField Module Matrix

namespace TauCeti.GaloisRep

variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n]

section Terms

variable (ρ : (Ω ≃ₐ[E] Ω) →* Matrix n n O)

open scoped Matrix.Module

/-- The restrictions to the decomposition group of the place `B` of `Ω` of the locally constant
cocycles `c : G_E → Vⁿ` for `ρ`, that is, with `c(gh) = c(g) + ρ(g) c(h)`. -/
noncomputable def localCocycles (B : ValuationSubring Ω) (V : Type*) [AddCommGroup V] [Module O V] :
    Submodule O (B.decompositionSubgroup E → n → V) :=
  (cocycleSelmerModule O (n → V) ρ ∅ ∅).map
    (LinearMap.funLeft O (n → V) (B.decompositionSubgroup E).subtype)

/-- The local term of `ρ` at a place `B` of `Ω`: the supremum over `a ≠ 0` of the excess of the
length of `localCocycles ρ B (O ⧸ a)` over the length of `(O ⧸ a)ⁿ`. -/
noncomputable def localTerm (B : ValuationSubring Ω) : ℕ∞ :=
  ⨆ (a : O) (_ : a ≠ 0), length O (localCocycles ρ B (O ⧸ Ideal.span {a})) -
    length O (n → O ⧸ Ideal.span {a})

open scoped Classical in
/-- The sum of the local terms of `ρ` at the places `B w` for the `w ∈ S` with `(ℓ : 𝓞 E) ∉ w`. -/
noncomputable def placeTerms (ℓ : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (B : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω) : ℕ∞ :=
  ∑ w ∈ S with (ℓ : 𝓞 E) ∉ w.asIdeal, localTerm ρ (B w)

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- The sum of the valuations of `det(ρ g - 1)` at `g = g₀` and `g = (c g₀)⁻¹`. -/
noncomputable def firstPrimeTerm (c : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[E] Ω)) (g₀ : Ω ≃ₐ[E] Ω) : ℕ∞ :=
  IsDiscreteValuationRing.addVal O (ρ g₀ - 1).det +
    IsDiscreteValuationRing.addVal O (ρ (c g₀)⁻¹ - 1).det

end Terms

variable (ℓ : ℕ) (O n) [IsDomain O] [IsDiscreteValuationRing O]

open scoped Classical Finset in
/-- A **Selmer datum** for the finite set `S₀` of places, the element `g₀`, the character `χ` and
the endomorphism `c` of `G_E = Gal(Ω/E)`: an action `ρ` on `T = Oⁿ`, locally constant modulo
every `a ≠ 0`, a finite set `S ⊆ S₀` of places containing those above `ℓ` outside which `T` is
unramified, a place `B w` of `Ω` over each `w ∈ S`, a finitely generated module `Z w` of maps from
the decomposition group of `B w` to `T` containing the coboundaries for each `w ∣ ℓ`, and an
element `γ_*`, inertial at a place of `S` prime to `ℓ`, such that `γ_*` and `(c γ_*)⁻¹` act by a
scalar `ζ_*` with `ζ_*² - 1` a unit. The global term and the local terms are finite. -/
structure SelmerDatum (S₀ : Finset (HeightOneSpectrum (𝓞 E))) (g₀ : Ω ≃ₐ[E] Ω)
    (χ : (Ω ≃ₐ[E] Ω) →* Oˣ) (c : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[E] Ω)) where
  /-- The rank of `T` is at least `1`. -/
  nonempty : Nonempty n
  /-- The action on `T = Oⁿ`. -/
  ρ : (Ω ≃ₐ[E] Ω) →* Matrix n n O
  /-- `ρ` is locally constant modulo every `a ≠ 0`. -/
  isLocallyConstant (a : O) (ha : a ≠ 0) :
    IsLocallyConstant fun g ↦ (ρ g).map (Ideal.Quotient.mk (Ideal.span {a}))
  /-- The set `S` of places where `T` may ramify. -/
  places : Finset (HeightOneSpectrum (𝓞 E))
  /-- `S ⊆ S₀`. -/
  subset : places ⊆ S₀
  /-- `S` contains the places above `ℓ`. -/
  mem_places (w : HeightOneSpectrum (𝓞 E)) : (ℓ : 𝓞 E) ∈ w.asIdeal → w ∈ places
  /-- `T` is unramified outside `S`. -/
  unramified : ∀ g ∈ inertiaAbove E Ω (places : Set (HeightOneSpectrum (𝓞 E)))ᶜ, ρ g = 1
  /-- The chosen place of `Ω` over each place of `S`. -/
  place : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω
  /-- `place w` lies over `w`. -/
  liesOver (w : HeightOneSpectrum (𝓞 E)) : (place w).LiesOver w
  /-- The module `Z_w` of maps from the decomposition group at `place w` to `T`, for `w ∣ ℓ`. -/
  Z (w : HeightOneSpectrum (𝓞 E)) : Submodule O ((place w).decompositionSubgroup E → n → O)
  /-- `Z_w` is finitely generated for `w ∣ ℓ`. -/
  finite_Z (w : HeightOneSpectrum (𝓞 E)) : (ℓ : 𝓞 E) ∈ w.asIdeal → Module.Finite O (Z w)
  /-- `Z_w` contains the coboundaries. -/
  coboundary_mem_Z (w : HeightOneSpectrum (𝓞 E)) (b : n → O) :
    (fun g : (place w).decompositionSubgroup E ↦ ρ g *ᵥ b - b) ∈ Z w
  /-- `T ⊗ k` is absolutely irreducible, in Burnside's form: the `ρ g` span `Mₙ(O)`. -/
  span_range_eq_top : Submodule.span O (Set.range ρ) = ⊤
  /-- `∑_{w ∣ ℓ} rk Z_w ≤ (#{w ∣ ℓ} + #{infinite places}) · n`. -/
  sum_finrank_Z_le : ∑ w ∈ places with (ℓ : 𝓞 E) ∈ w.asIdeal, finrank O (Z w) ≤
    (#{w ∈ places | (ℓ : 𝓞 E) ∈ w.asIdeal} + Fintype.card (InfinitePlace E)) * Fintype.card n
  /-- The global term is finite. -/
  congruenceTerm_ne_top : ρ.congruenceTerm χ c ≠ ⊤
  /-- The local terms are finite. -/
  localTerms_ne_top : placeTerms ρ ℓ places place + firstPrimeTerm ρ c g₀ ≠ ⊤
  /-- The element `γ_*`. -/
  γ : Ω ≃ₐ[E] Ω
  /-- The scalar `ζ_*`. -/
  ζ : O
  /-- `γ_*` is inertial at a place of `S` prime to `ℓ`. -/
  γ_mem_inertiaAbove :
    γ ∈ inertiaAbove E Ω {w | w ∈ places ∧ (ℓ : 𝓞 E) ∉ w.asIdeal}
  /-- `γ_*` acts on `T` by `ζ_*`. -/
  ρ_γ : ρ γ = ζ • 1
  /-- `(c γ_*)⁻¹` acts on `T` by `ζ_*`. -/
  ρ_inv_c_γ : ρ (c γ)⁻¹ = ζ • 1
  /-- `ζ_*² - 1` is a unit. -/
  isUnit_sq_sub_one : IsUnit (ζ ^ 2 - 1)

namespace SelmerDatum

variable {ℓ O n} {S₀ : Finset (HeightOneSpectrum (𝓞 E))} {g₀ : Ω ≃ₐ[E] Ω}
  {χ : (Ω ≃ₐ[E] Ω) →* Oˣ} {c : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[E] Ω)}
  (T : SelmerDatum O n ℓ S₀ g₀ χ c)

/-- The number `β` of a Selmer datum: its global term plus its local terms. -/
noncomputable def β : ℕ∞ :=
  T.ρ.congruenceTerm χ c + (placeTerms T.ρ ℓ T.places T.place + firstPrimeTerm T.ρ c g₀)

/-- `β` is finite. -/
theorem β_ne_top : T.β ≠ ⊤ := WithTop.add_ne_top.2 ⟨T.congruenceTerm_ne_top, T.localTerms_ne_top⟩

/-- `ζ_* - 1` is a unit, since `ζ_*² - 1 = (ζ_* + 1)(ζ_* - 1)` is. -/
theorem isUnit_ζ_sub_one : IsUnit (T.ζ - 1) :=
  isUnit_of_mul_isUnit_right (x := T.ζ + 1) (by simpa [sq, mul_self_sub_one] using
    T.isUnit_sq_sub_one)

end SelmerDatum

end TauCeti.GaloisRep
