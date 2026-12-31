/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.U1ClassGroup
public import TauCeti.Algebra.MonoidAlgebra.Eval
public import TauCeti.NumberTheory.GaloisRepresentation.FromU1

/-!
# Characters that come from `U(1)` factor through `Cl_Q`

Let `E` be a CM field, `G_E = Gal(E^alg/E)`, `Art_E` the Artin map on finite ideles
(`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`), and `Cl_Q` the norm-one class group of a set
`Q` of finite places (`TauCeti.GlobalNumberFields.U1ClassGroup Q`), a quotient of the finite
ideles through `y ↦ [y / star y]` (`TauCeti.GlobalNumberFields.divConjClass Q`). A Galois character
`χ` that comes from `U(1)` for some `S` and for `Q` (`TauCeti.GaloisRep.IsFromU1 S Q χ`) factors
through `Cl_Q`: `χ(g)` depends only on `[y / star y]` when `g` represents `Art_E(y)`.

A *Galois lift* of `Cl_Q` (`TauCeti.GaloisRep.IsGaloisLift Q lift`) chooses for each class `c` an
element `g_c ∈ G_E` representing `Art_E(y)` for some `y` with `[y / star y] = c`;
`TauCeti.GaloisRep.galoisLift Q` is one. The value `Σ_c a_c χ(g_c)` of such a `χ` at an element
`Σ_c a_c [c]` of the group ring of `Cl_Q` (`TauCeti.evalMonoidAlgebra`) does not depend on the
Galois lift.

## Main definitions

* `TauCeti.GaloisRep.IsGaloisLift Q lift`: `lift` is a Galois lift of `Cl_Q`.
* `TauCeti.GaloisRep.galoisLift Q`: a chosen Galois lift.

## Main results

* `TauCeti.GaloisRep.isGaloisLift_galoisLift`: the chosen lift is a Galois lift.

* `TauCeti.GaloisRep.IsFromU1.exists_u1ClassGroup_hom`: a character that comes from `U(1)` for `S`
  and `Q` induces a homomorphism `η : Cl_Q → C` with `η [y / star y] = χ(g)` whenever `g` represents
  `Art_E(y)`.
* `TauCeti.GaloisRep.IsFromU1.apply_eq_apply_of_divConjClass_eq`: such a `χ` takes equal values at
  representatives of `Art_E(y)` and `Art_E(y')` when `[y / star y] = [y' / star y']`.
* `TauCeti.GaloisRep.IsFromU1.apply_eq_apply_of_isGaloisLift`: two Galois lifts give `χ` the same
  value at every class.
* `TauCeti.GaloisRep.IsFromU1.apply_galoisLift_divConjClass`: `χ(galoisLift Q [y / star y]) = χ(g)`
  whenever `g` represents `Art_E(y)`.
* `TauCeti.GaloisRep.IsFromU1.evalMonoidAlgebra_eq_of_isGaloisLift`: the value of such a `χ` at an
  element of `MonoidAlgebra O Cl_Q` is the same for any two Galois lifts.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/Selmer/StickelbergerSystems.lean`: `New.Selmer.galoisLift`,
`New.IsFromU1.exists_u1ClassGroup_hom` and `New.IsFromU1.apply_galoisLift`. Here the predicate
`IsFromU1` is Tau Ceti's, and the independence of the lifts is stated for every Galois lift.
-/

public section

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-! ### Characters that come from `U(1)` factor through `Cl_Q` -/

namespace IsFromU1

variable {C : Type*} [CommMonoid C] {S Q : Set (HeightOneSpectrum (𝓞 E))}
  {χ : Field.absoluteGaloisGroup E →* C}

/-- **Characters that come from `U(1)` factor through `Cl_Q`.** If `χ` comes from `U(1)` for `S`
and `Q`, there is a homomorphism `η : Cl_Q → C` with `η [y / star y] = χ(g)` whenever `g`
represents `Art_E(y)`. -/
theorem exists_u1ClassGroup_hom (h : IsFromU1 S Q χ) :
    ∃ η : U1ClassGroup Q →* C, ∀ (y : (𝔸ᶠ[E])ˣ) (g : Field.absoluteGaloisGroup E),
      (g : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E y →
        η (divConjClass Q y) = χ g := by
  obtain ⟨η, hprincipal, hunit, hartin⟩ := h.exists_ideleChar
  let η₀ : unitarySubgroup (𝔸ᶠ[E])ˣ →* C := η.comp (unitarySubgroup (𝔸ᶠ[E])ˣ).subtype
  have hle : u1ClassSubgroup Q ≤ η₀.ker := by
    refine u1ClassSubgroup_le_iff.2 ⟨fun u ⟨x, hx⟩ ↦ ?_, fun u hu hQ ↦ ?_⟩
    · simpa [η₀, ← hx] using hprincipal x
    · -- An integral unit is a unit off every set of places.
      have hu' : (u : (𝔸ᶠ[E])ˣ) ∈ FiniteAdeleRing.sIntegralUnits (𝓞 E) E
          (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) := by
        rw [← FiniteAdeleRing.sIntegralUnits_empty] at hu
        exact FiniteAdeleRing.sIntegralUnits_mono (𝓞 E) E (Set.empty_subset _) hu
      exact hunit _ hu' fun w hw ↦ hQ w hw.1
  refine ⟨QuotientGroup.lift _ η₀ hle, fun y g hg ↦ ?_⟩
  rw [divConjClass_apply, QuotientGroup.lift_mk, hartin y g hg]
  simp [η₀]

/-- If `χ` comes from `U(1)` for `S` and `Q`, then `χ(g) = χ(g')` whenever `g` and `g'` represent
`Art_E(y)` and `Art_E(y')` and `y / star y`, `y' / star y'` have the same class in `Cl_Q`. -/
theorem apply_eq_apply_of_divConjClass_eq (h : IsFromU1 S Q χ) {y y' : (𝔸ᶠ[E])ˣ}
    {g g' : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E y)
    (hg' : (g' : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E y')
    (hy : divConjClass Q y = divConjClass Q y') : χ g = χ g' := by
  obtain ⟨η, hη⟩ := h.exists_u1ClassGroup_hom
  rw [← hη y g hg, ← hη y' g' hg', hy]

end IsFromU1

/-! ### Galois lifts of the classes of `Cl_Q` -/

/-- A map `lift : Cl_Q → G_E` is a *Galois lift* if every `lift c` represents `Art_E(y)` for a
finite idele `y` with `[y / star y] = c`. -/
def IsGaloisLift (Q : Set (HeightOneSpectrum (𝓞 E)))
    (lift : U1ClassGroup Q → Field.absoluteGaloisGroup E) : Prop :=
  ∀ c, ∃ y : (𝔸ᶠ[E])ˣ, divConjClass Q y = c ∧
    (lift c : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E y

/-- The defining property of a Galois lift, as a rewrite rule. -/
theorem isGaloisLift_iff {Q : Set (HeightOneSpectrum (𝓞 E))}
    {lift : U1ClassGroup Q → Field.absoluteGaloisGroup E} :
    IsGaloisLift Q lift ↔ ∀ c, ∃ y : (𝔸ᶠ[E])ˣ, divConjClass Q y = c ∧
      (lift c : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E y :=
  Iff.rfl

/-- A chosen Galois lift of the classes of `Cl_Q`: for a class `c`, an element of `G_E`
representing `Art_E(y)` for a chosen `y` with `[y / star y] = c`. -/
noncomputable def galoisLift (Q : Set (HeightOneSpectrum (𝓞 E))) (c : U1ClassGroup Q) :
    Field.absoluteGaloisGroup E :=
  Function.surjInv (QuotientGroup.mk_surjective (s := _))
    (finiteIdeleArtinMap E (Function.surjInv (divConjClass_surjective Q) c))

/-- The chosen lift `galoisLift Q` is a Galois lift. -/
theorem isGaloisLift_galoisLift (Q : Set (HeightOneSpectrum (𝓞 E))) :
    IsGaloisLift Q (galoisLift Q) := fun c ↦
  ⟨_, Function.surjInv_eq (divConjClass_surjective Q) c,
    Function.surjInv_eq (QuotientGroup.mk_surjective (s := _)) _⟩

namespace IsFromU1

variable {C : Type*} [CommMonoid C] {S Q : Set (HeightOneSpectrum (𝓞 E))}
  {χ : Field.absoluteGaloisGroup E →* C}

/-- If `χ` comes from `U(1)` for `S` and `Q`, two Galois lifts of `Cl_Q` give `χ` the same value
at every class. -/
theorem apply_eq_apply_of_isGaloisLift (h : IsFromU1 S Q χ)
    {lift lift' : U1ClassGroup Q → Field.absoluteGaloisGroup E} (hlift : IsGaloisLift Q lift)
    (hlift' : IsGaloisLift Q lift') (c : U1ClassGroup Q) : χ (lift c) = χ (lift' c) := by
  obtain ⟨y, hy, hg⟩ := hlift c
  obtain ⟨y', hy', hg'⟩ := hlift' c
  exact h.apply_eq_apply_of_divConjClass_eq hg hg' (hy.trans hy'.symm)

/-- If `χ` comes from `U(1)` for `S` and `Q`, then `χ(galoisLift Q [y / star y]) = χ(g)` whenever
`g` represents `Art_E(y)`. -/
theorem apply_galoisLift_divConjClass (h : IsFromU1 S Q χ) {y : (𝔸ᶠ[E])ˣ}
    {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E y) :
    χ (galoisLift Q (divConjClass Q y)) = χ g := by
  obtain ⟨y', hy', hg'⟩ := isGaloisLift_galoisLift Q (divConjClass Q y)
  exact h.apply_eq_apply_of_divConjClass_eq hg' hg hy'

/-- **The value at a group-ring element does not depend on the lifts.** If `χ` comes from `U(1)`
for `S` and `Q`, its value `Σ_c a_c χ(g_c)` at `Σ_c a_c [c] ∈ O[Cl_Q]` is the same for any two
Galois lifts `c ↦ g_c`. -/
theorem evalMonoidAlgebra_eq_of_isGaloisLift {O R : Type*} [Semiring O] [CommSemiring R]
    [Module O R] {χ : Field.absoluteGaloisGroup E →* R} (h : IsFromU1 S Q χ)
    {lift lift' : U1ClassGroup Q → Field.absoluteGaloisGroup E} (hlift : IsGaloisLift Q lift)
    (hlift' : IsGaloisLift Q lift') (a : MonoidAlgebra O (U1ClassGroup Q)) :
    evalMonoidAlgebra lift χ a = evalMonoidAlgebra lift' χ a :=
  evalMonoidAlgebra_eq_of_comp_eq (h.apply_eq_apply_of_isGaloisLift hlift hlift') a

end IsFromU1

end TauCeti.GaloisRep
