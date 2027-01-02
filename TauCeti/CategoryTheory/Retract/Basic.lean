/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Retract
import Mathlib.Data.Fintype.EquivFin

/-!
# Retracts

This module extends `Mathlib.CategoryTheory.Retract` with two composition lemmas, the
uniqueness of the retract that splits an idempotent, the vanishing of morphisms from a retract, the
nonvanishing of the two morphisms of a nonzero retract, the finiteness of the endomorphisms of a
retract, and the reflection of retracts along a fully faithful functor.

* `CategoryTheory.Retract.r_comp_i_idempotent`: the ambient idempotence equation of a retract.
* `CategoryTheory.Retract.isoOfIso`: an isomorphism that identifies the idempotents of two retracts
  induces an isomorphism of the retracts.
* `CategoryTheory.Retract.preimage_comp_preimage`: composition of preimages of transition maps
  between objects in the image of a fully faithful functor that share a common retract.
* `CategoryTheory.Retract.hom_eq_zero`: if every morphism from `Y` to `Z` vanishes, then so does
  every morphism to `Z` from a retract of `Y`.
* `CategoryTheory.Retract.i_ne_zero` and `CategoryTheory.Retract.r_ne_zero`: the inclusion and the
  retraction of a nonzero retract are nonzero.
* `CategoryTheory.Retract.finite_end`: a retract of an object with finitely many endomorphisms has
  finitely many endomorphisms.
* `CategoryTheory.Functor.FullyFaithful.preimageRetract`: if `G.obj X` is a retract of `G.obj Y`
  for a fully faithful `G`, then `X` is a retract of `Y`.
-/

public section

namespace CategoryTheory.Retract

variable {C : Type*} [Category* C]

/-- The projection followed by the inclusion of a `Retract` is idempotent. -/
theorem r_comp_i_idempotent {X Y : C} (e : Retract X Y) :
    (e.r ≫ e.i) ≫ (e.r ≫ e.i) = e.r ≫ e.i := by
  simp only [Category.assoc, Retract.retract_assoc]

/-- An isomorphism `e : Y ≅ Y'` that identifies the idempotent of a retract `X` of `Y` with that of
a retract `X'` of `Y'` induces an isomorphism `X ≅ X'`. For `e` the identity, this says that the
splitting of an idempotent is unique. -/
def isoOfIso {X Y X' Y' : C} (h : Retract X Y) (h' : Retract X' Y') (e : Y ≅ Y')
    (he : (h.r ≫ h.i) ≫ e.hom = e.hom ≫ h'.r ≫ h'.i) : X ≅ X' where
  hom := h.i ≫ e.hom ≫ h'.r
  inv := h'.i ≫ e.inv ≫ h.r
  hom_inv_id := by
    have h₁ : (h.i ≫ (e.hom ≫ h'.r ≫ h'.i) ≫ e.inv) ≫ h.r = 𝟙 X := by simp [← he]
    simpa using h₁
  inv_hom_id := by
    have h₁ : (h'.i ≫ e.inv ≫ (h.r ≫ h.i) ≫ e.hom) ≫ h'.r = 𝟙 X' := by simp [he]
    simpa using h₁

@[simp]
theorem isoOfIso_hom {X Y X' Y' : C} (h : Retract X Y) (h' : Retract X' Y') (e : Y ≅ Y')
    (he : (h.r ≫ h.i) ≫ e.hom = e.hom ≫ h'.r ≫ h'.i) :
    (h.isoOfIso h' e he).hom = h.i ≫ e.hom ≫ h'.r := (rfl)

@[simp]
theorem isoOfIso_inv {X Y X' Y' : C} (h : Retract X Y) (h' : Retract X' Y') (e : Y ≅ Y')
    (he : (h.r ≫ h.i) ≫ e.hom = e.hom ≫ h'.r ≫ h'.i) :
    (h.isoOfIso h' e he).inv = h'.i ≫ e.inv ≫ h.r := (rfl)

/-- The isomorphism `isoOfIso` is compatible with the inclusions of the retracts. -/
@[reassoc]
theorem isoOfIso_hom_i {X Y X' Y' : C} (h : Retract X Y) (h' : Retract X' Y') (e : Y ≅ Y')
    (he : (h.r ≫ h.i) ≫ e.hom = e.hom ≫ h'.r ≫ h'.i) :
    (h.isoOfIso h' e he).hom ≫ h'.i = h.i ≫ e.hom := by
  simp [← he]

/-- The isomorphism `isoOfIso` is compatible with the retractions. -/
@[reassoc]
theorem r_isoOfIso_hom {X Y X' Y' : C} (h : Retract X Y) (h' : Retract X' Y') (e : Y ≅ Y')
    (he : (h.r ≫ h.i) ≫ e.hom = e.hom ≫ h'.r ≫ h'.i) :
    h.r ≫ (h.isoOfIso h' e he).hom = e.hom ≫ h'.r := by
  simpa using he =≫ h'.r

/-- If `Q` is a common retract of three objects in the image of a fully faithful functor `F`,
the preimages of `s₁.r ≫ s₂.i` and `s₂.r ≫ s₃.i` compose to the preimage of `s₁.r ≫ s₃.i`. -/
@[reassoc (attr := simp)]
theorem preimage_comp_preimage {D : Type*} [Category* D] {F : C ⥤ D} [F.Full] [F.Faithful]
    {Q : D} {A₁ A₂ A₃ : C}
    (s₁ : Retract Q (F.obj A₁)) (s₂ : Retract Q (F.obj A₂)) (s₃ : Retract Q (F.obj A₃)) :
    F.preimage (s₁.r ≫ s₂.i) ≫ F.preimage (s₂.r ≫ s₃.i) = F.preimage (s₁.r ≫ s₃.i) :=
  F.map_injective (by simp)

open Limits in
/-- If every morphism from `Y` to `Z` vanishes, then so does every morphism to `Z` from a retract
of `Y`. -/
theorem hom_eq_zero [HasZeroMorphisms C] {X Y Z : C} (r : Retract X Y) (h : ∀ φ : Y ⟶ Z, φ = 0)
    (φ : X ⟶ Z) : φ = 0 :=
  zero_of_epi_comp r.r (h (r.r ≫ φ))

open Limits in
/-- The inclusion of a nonzero retract is nonzero. -/
theorem i_ne_zero [HasZeroMorphisms C] {X Y : C} (r : Retract X Y) (hX : ¬IsZero X) : r.i ≠ 0 :=
  fun h ↦ hX (IsZero.of_mono_eq_zero r.i h)

open Limits in
/-- The retraction onto a nonzero retract is nonzero. -/
theorem r_ne_zero [HasZeroMorphisms C] {X Y : C} (r : Retract X Y) (hX : ¬IsZero X) : r.r ≠ 0 :=
  fun h ↦ hX (IsZero.of_epi_eq_zero r.r h)

/-- A retract `X` of an object `Y` with finitely many endomorphisms has finitely many endomorphisms:
`φ ↦ r.r ≫ φ ≫ r.i` embeds `End X` into `End Y`. -/
theorem finite_end {X Y : C} (r : Retract X Y) [Finite (End Y)] : Finite (End X) := by
  refine Finite.of_injective (fun φ : End X ↦ (End.of (r.r ≫ φ.asHom ≫ r.i) : End Y))
    fun φ ψ h ↦ End.ext ?_
  simpa using congr(r.i ≫ ($h).asHom ≫ r.r)

end CategoryTheory.Retract

namespace CategoryTheory.Functor.FullyFaithful

/-- A fully faithful functor reflects retracts: if `G.obj X` is a retract of `G.obj Y`, then `X`
is a retract of `Y`, through the preimages of the two morphisms. -/
@[expose, simps]
def preimageRetract {D E : Type*} [Category* D] [Category* E] {G : D ⥤ E}
    (hG : G.FullyFaithful) {X Y : D} (r : Retract (G.obj X) (G.obj Y)) : Retract X Y where
  i := hG.preimage r.i
  r := hG.preimage r.r
  retract := hG.map_injective (by simp)

end CategoryTheory.Functor.FullyFaithful
