/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RepresentationTheory.CharacterModule.CongruenceTerm
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic

/-!
# Selmer data

Let `E` be a field (a CM field in the application) inside a field `Ω`, `G_E = Gal(Ω/E)` the group
`Ω ≃ₐ[E] Ω` with the Krull topology, `O` a discrete valuation ring with residue field `k`, and
`T = Oⁿ` a lattice with an action `ρ : G_E →* Mₙ(O)`. For `a ≠ 0` in `O` let `W = (O ⧸ a)ⁿ`. The
terms below are stated for any (topological) group `G` in place of `G_E`:

* the global term `MonoidHom.congruenceTerm ρ χ c`, for a character `χ` (the cyclotomic character
  in the application) and an endomorphism `c` of `G` (conjugation by complex conjugation);
* the local term `MonoidHom.localTerm ρ H` at a subgroup `H` (the decomposition group of a place):
  the supremum over `a ≠ 0` of the excess over the length of `W` of the length of the restrictions
  to `H` of the locally constant cocycles `G → W` (`MonoidHom.restrictedCocycles`);
* the first-prime term `MonoidHom.firstPrimeTerm ρ c g₀`, the sum of the valuations of
  `det(ρ g - 1)` at `g = g₀` and `g = (c g₀)⁻¹`. In the application `g₀ ∈ G_E` is fixed in
  advance, inertial at a place of `S₀` prime to `ℓ` (a tame generator there). The Frobenius
  element at the first auxiliary prime `P₀` is later chosen in a neighbourhood of `g₀`, so this
  term bounds the cost of the conditions at `P₀` and its conjugate.

Selmer data are the input of the bounds for the Selmer groups of the anticyclotomic twists of `T`,
and their number `β` is the constant in those bounds. A **Selmer datum**
(`TauCeti.GaloisRep.SelmerDatum`) for a number field `E` bundles such a `ρ` with

* local constancy of `ρ` modulo every `a ≠ 0`;
* a finite set `S` of places, inside a given `S₀` and containing the places above `ℓ`, outside
  which `ρ` is unramified, and a place `B_w` of `Ω` over each `w ∈ S`;
* for each `w ∣ ℓ`, a finitely generated saturated module `Z_w` of continuous cocycles from the
  decomposition group at `B_w` to `T` containing the coboundaries, whose classes are the local
  condition `L_w ⊆ H¹(E_w, T)`, with
  `∑_{w ∣ ℓ} rk Z_w ≤ (#{w ∣ ℓ} + #{infinite places}) · n`;
* absolute irreducibility of `T ⊗ k` in Burnside's form: the `ρ g` span `Mₙ(O)`;
* finite global and local terms;
* an element `γ_*` inertial at a place of `S` prime to `ℓ` such that `γ_*` and `(c γ_*)⁻¹` act by
  a scalar `ζ_*` with `ζ_*² - 1` a unit.

Its number `β` (`TauCeti.GaloisRep.SelmerDatum.β`) is the global term plus the local terms. A
Selmer datum is the Galois-theoretic input of these bounds; it is not an instance of
`TauCeti.SelmerData`, the module-theoretic diagram of localisation maps and local conditions whose
Selmer module is cut out by them.

## Main definitions

* `MonoidHom.restrictedCocycles`: restrictions of the locally constant cocycles to a subgroup.
* `MonoidHom.localTerm`, `MonoidHom.localTermSum`, `MonoidHom.firstPrimeTerm`: the local terms.
* `TauCeti.GaloisRep.SelmerDatum`: a Selmer datum.
* `TauCeti.GaloisRep.SelmerDatum.β`: the global term plus the local terms.

## Main results

* `MonoidHom.mem_restrictedCocycles_iff`, `MonoidHom.le_localTerm`, `MonoidHom.localTerm_le_iff`,
  `MonoidHom.localTermSum_def`, `MonoidHom.firstPrimeTerm_def`,
  `TauCeti.GaloisRep.SelmerDatum.β_def`: the terms unfolded.
* `TauCeti.GaloisRep.SelmerDatum.β_ne_top`: `β` is finite.
* `TauCeti.GaloisRep.SelmerDatum.ρ_γ_apply_self`: `ζ_*` is each diagonal entry of `ρ γ_*`.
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
here `Ω`, the places `B_w`, the character `χ` and the endomorphism `c` are parameters, the local
terms are stated for any group, and local constancy is asked modulo every nonzero `a`.
-/

public section

open IsDedekindDomain NumberField Module Matrix

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n]

namespace MonoidHom

section Local

variable {G : Type*} [Group G] [TopologicalSpace G] (ρ : G →* Matrix n n O)

open scoped Matrix.Module

/-- The restrictions to the subgroup `H` of the locally constant cocycles `c : G → Vⁿ` for `ρ`,
that is, with `c(gh) = c(g) + ρ(g) c(h)`. -/
noncomputable def restrictedCocycles (H : Subgroup G) (V : Type*) [AddCommGroup V] [Module O V] :
    Submodule O (H → n → V) :=
  (TauCeti.cocycleSelmerModule O (n → V) ρ ∅ ∅).map (LinearMap.funLeft O (n → V) H.subtype)

variable {ρ} in
/-- A map on `H` is a restricted cocycle exactly when it is the restriction of a locally constant
cocycle of `G`. -/
@[simp]
theorem mem_restrictedCocycles_iff {H : Subgroup G} {V : Type*} [AddCommGroup V] [Module O V]
    {f : H → n → V} :
    f ∈ ρ.restrictedCocycles H V ↔
      ∃ z ∈ TauCeti.cocycleSelmerModule O (n → V) ρ ∅ ∅, ∀ g : H, f g = z g := by
  rw [restrictedCocycles, Submodule.mem_map]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  -- `funLeft` evaluates `z` at the image of `g` in `G`
  exact ⟨fun h g ↦ (congrFun h g).symm, fun h ↦ funext fun g ↦ (h g).symm⟩

/-- The local term of `ρ` at a subgroup `H`: the supremum over `a ≠ 0` of the excess of the length
of `ρ.restrictedCocycles H (O ⧸ a)` over the length of `(O ⧸ a)ⁿ`. -/
noncomputable def localTerm (H : Subgroup G) : ℕ∞ :=
  ⨆ (a : O) (_ : a ≠ 0), length O (ρ.restrictedCocycles H (O ⧸ Ideal.span {a})) -
    length O (n → O ⧸ Ideal.span {a})

/-- Each `a ≠ 0` gives a lower bound for the local term. -/
theorem le_localTerm (H : Subgroup G) {a : O} (ha : a ≠ 0) :
    length O (ρ.restrictedCocycles H (O ⧸ Ideal.span {a})) - length O (n → O ⧸ Ideal.span {a}) ≤
      ρ.localTerm H :=
  le_iSup₂_of_le a ha le_rfl

/-- The local term is at most `b` exactly when the excess is at most `b` for every `a ≠ 0`. -/
theorem localTerm_le_iff (H : Subgroup G) {b : ℕ∞} :
    ρ.localTerm H ≤ b ↔ ∀ a : O, a ≠ 0 →
      length O (ρ.restrictedCocycles H (O ⧸ Ideal.span {a})) -
        length O (n → O ⧸ Ideal.span {a}) ≤ b :=
  iSup₂_le_iff

end Local

section Places

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] (ρ : (Ω ≃ₐ[E] Ω) →* Matrix n n O)

open scoped Classical in
/-- The sum of the local terms of `ρ` at the decomposition groups of the places `B w` for the
`w ∈ S` with `(ℓ : 𝓞 E) ∉ w`. -/
noncomputable def localTermSum (ℓ : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (B : S → ValuationSubring Ω) : ℕ∞ :=
  ∑ w : S with (ℓ : 𝓞 E) ∉ w.val.asIdeal, ρ.localTerm ((B w).decompositionSubgroup E)

open scoped Classical in
/-- `ρ.localTermSum ℓ S B` is the sum of the local terms at the places of `S` prime to `ℓ`. -/
theorem localTermSum_def (ℓ : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (B : S → ValuationSubring Ω) :
    ρ.localTermSum ℓ S B =
      ∑ w : S with (ℓ : 𝓞 E) ∉ w.val.asIdeal, ρ.localTerm ((B w).decompositionSubgroup E) :=
  (rfl)

end Places

variable {G : Type*} [Group G] (ρ : G →* Matrix n n O) [IsDomain O] [IsDiscreteValuationRing O]

/-- The sum of the valuations of `det(ρ g - 1)` at `g = g₀` and `g = (c g₀)⁻¹`. -/
noncomputable def firstPrimeTerm (c : G →* G) (g₀ : G) : ℕ∞ :=
  IsDiscreteValuationRing.addVal O (ρ g₀ - 1).det +
    IsDiscreteValuationRing.addVal O (ρ (c g₀)⁻¹ - 1).det

/-- `ρ.firstPrimeTerm c g₀` is `v(det(ρ g₀ - 1)) + v(det(ρ (c g₀)⁻¹ - 1))`. -/
theorem firstPrimeTerm_def (c : G →* G) (g₀ : G) :
    ρ.firstPrimeTerm c g₀ = IsDiscreteValuationRing.addVal O (ρ g₀ - 1).det +
      IsDiscreteValuationRing.addVal O (ρ (c g₀)⁻¹ - 1).det :=
  (rfl)

end MonoidHom

namespace TauCeti.GaloisRep

open scoped Matrix.Module

variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (ℓ : ℕ) (O n)
  [IsDomain O] [IsDiscreteValuationRing O]

open scoped Classical in
/-- A **Selmer datum** for the finite set `S₀` of places, the element `g₀` (in the application
inertial at a place of `S₀` prime to `ℓ`; the Frobenius element at the first auxiliary prime is
later chosen near it, and `g₀` enters only through `firstPrimeTerm`), the character `χ` and the
endomorphism `c` of `G_E = Gal(Ω/E)`: an action `ρ` on `T = Oⁿ` with

* `ρ` locally constant modulo every `a ≠ 0`;
* a finite set `S ⊆ S₀` of places, containing those above `ℓ`, outside which `T` is unramified,
  and a place `B w` of `Ω` over each `w ∈ S`;
* for each `w ∣ ℓ`, a finitely generated saturated module `Z w` of continuous cocycles from the
  decomposition group of `B w` to `T` containing the coboundaries (its classes are the local
  condition `L_w ⊆ H¹(E_w, T)`), with
  `∑_{w ∣ ℓ} rk Z_w ≤ (#{w ∣ ℓ} + #{infinite places}) · n`;
* `T ⊗ k` absolutely irreducible, for the residue field `k` of `O`, in Burnside's form: the `ρ g`
  span `Mₙ(O)`;
* the global term and the local terms finite;
* an element `γ_*`, inertial at a place of `S` prime to `ℓ`, such that `γ_*` and `(c γ_*)⁻¹` act
  by a scalar `ζ_*` with `ζ_*² - 1` a unit. -/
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
  place : places → ValuationSubring Ω
  /-- `place w` lies over `w`. -/
  liesOver (w : places) : (place w).LiesOver w.val
  /-- The module `Z_w` of cocycles from the decomposition group at `place w` to `T`, for
  `w ∣ ℓ`. -/
  Z (w : {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) :
    Submodule O ((place w).decompositionSubgroup E → n → O)
  /-- The members of `Z_w` are cocycles for `ρ`. -/
  apply_mul_of_mem_Z (w : {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) {z} (hz : z ∈ Z w)
    (g h : (place w).decompositionSubgroup E) : z (g * h) = z g + ρ g *ᵥ z h
  /-- The members of `Z_w` are continuous: locally constant modulo every `a ≠ 0`. -/
  isLocallyConstant_of_mem_Z (w : {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) {z} (hz : z ∈ Z w)
    (a : O) (ha : a ≠ 0) :
    IsLocallyConstant fun g : (place w).decompositionSubgroup E ↦
      fun i ↦ Ideal.Quotient.mk (Ideal.span {a}) (z g i)
  /-- `Z_w` is saturated: `a • z ∈ Z_w` with `a ≠ 0` implies `z ∈ Z_w`, so the classes of `Z_w`
  form a saturated submodule of `H¹`. -/
  mem_Z_of_smul_mem (w : {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) {z} (a : O) (ha : a ≠ 0)
    (h : a • z ∈ Z w) : z ∈ Z w
  /-- `Z_w` is finitely generated. -/
  finite_Z (w : {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) : Module.Finite O (Z w)
  /-- `Z_w` contains the coboundaries. -/
  coboundary_mem_Z (w : {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}) (b : n → O) :
    (fun g : (place w).decompositionSubgroup E ↦ ρ g *ᵥ b - b) ∈ Z w
  /-- `T ⊗ k` is absolutely irreducible, in Burnside's form: the `ρ g` span `Mₙ(O)`. -/
  span_range_eq_top : Submodule.span O (Set.range ρ) = ⊤
  /-- `∑_{w ∣ ℓ} rk Z_w ≤ (#{w ∣ ℓ} + #{infinite places}) · n`. -/
  sum_finrank_Z_le :
    ∑ w : {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal}, finrank O (Z w) ≤
      (Fintype.card {w : places // (ℓ : 𝓞 E) ∈ w.val.asIdeal} +
        Fintype.card (InfinitePlace E)) * Fintype.card n
  /-- The global term is finite. -/
  congruenceTerm_ne_top : ρ.congruenceTerm χ c ≠ ⊤
  /-- The local terms are finite. -/
  localTermSum_add_firstPrimeTerm_ne_top :
    ρ.localTermSum ℓ places place + ρ.firstPrimeTerm c g₀ ≠ ⊤
  /-- The element `γ_*`. -/
  γ : Ω ≃ₐ[E] Ω
  /-- The scalar `ζ_*`. -/
  ζ : O
  /-- `γ_*` is inertial at a place of `S` prime to `ℓ`. -/
  γ_mem_inertiaAbove : γ ∈ inertiaAbove E Ω {w | w ∈ places ∧ (ℓ : 𝓞 E) ∉ w.asIdeal}
  /-- `γ_*` acts on `T` by `ζ_*`. -/
  ρ_γ : ρ γ = ζ • 1
  /-- `(c γ_*)⁻¹` acts on `T` by `ζ_*`. -/
  ρ_inv_c_γ : ρ (c γ)⁻¹ = ζ • 1
  /-- `ζ_*² - 1` is a unit. -/
  isUnit_sq_sub_one : IsUnit (ζ ^ 2 - 1)

attribute [simp] SelmerDatum.ρ_γ SelmerDatum.ρ_inv_c_γ

namespace SelmerDatum

variable {ℓ O n} {S₀ : Finset (HeightOneSpectrum (𝓞 E))} {g₀ : Ω ≃ₐ[E] Ω}
  {χ : (Ω ≃ₐ[E] Ω) →* Oˣ} {c : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[E] Ω)}
  (T : SelmerDatum O n ℓ S₀ g₀ χ c)

/-- The number `β` of a Selmer datum: its global term plus its local terms. -/
noncomputable def β : ℕ∞ :=
  T.ρ.congruenceTerm χ c + (T.ρ.localTermSum ℓ T.places T.place + T.ρ.firstPrimeTerm c g₀)

/-- `β` is the global term plus the local terms. -/
theorem β_def : T.β =
    T.ρ.congruenceTerm χ c + (T.ρ.localTermSum ℓ T.places T.place + T.ρ.firstPrimeTerm c g₀) :=
  (rfl)

/-- `β` is finite. -/
theorem β_ne_top : T.β ≠ ⊤ :=
  WithTop.add_ne_top.2 ⟨T.congruenceTerm_ne_top, T.localTermSum_add_firstPrimeTerm_ne_top⟩

/-- `ζ_*` is each diagonal entry of `ρ γ_*`, so `ρ` and `γ_*` determine it, as `n` is
nonempty. -/
theorem ρ_γ_apply_self (i : n) : T.ρ T.γ i i = T.ζ := by
  simp

/-- `ζ_* - 1` is a unit, since `ζ_*² - 1 = (ζ_* + 1)(ζ_* - 1)` is. -/
theorem isUnit_ζ_sub_one : IsUnit (T.ζ - 1) :=
  isUnit_of_mul_isUnit_right (x := T.ζ + 1) (by simpa [sq, mul_self_sub_one] using
    T.isUnit_sq_sub_one)

end SelmerDatum

end TauCeti.GaloisRep
