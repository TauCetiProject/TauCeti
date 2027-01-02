/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic

/-!
# Dagger bicategories

A bicategory whose Hom categories carry daggers is a *dagger bicategory* when whiskering, on either
side, commutes with the dagger of 2-morphisms, and the associators and unitors are unitary. Only
2-morphisms have daggers; nothing is assumed about adjoints of 1-morphisms.

The endomorphisms of an object of a dagger bicategory form a dagger monoidal category. So notions
defined in dagger monoidal categories, such as Q-systems (`TauCeti.IsQSystem`), apply to
1-morphisms `b ⟶ b`. Conversely, a monoidal category with a dagger is a dagger monoidal category
exactly when the bicategory with one object that it defines is a dagger bicategory.

## Main declarations

* `TauCeti.DaggerBicategory`: compatibility of a bicategory with daggers on its Hom categories.
* `CategoryTheory.Bicategory.instDaggerMonoidalCategoryHom`: the endomorphisms of an object form a
  dagger monoidal category.
* `CategoryTheory.MonoidalSingleObj.daggerBicategory_iff`: dagger monoidal categories are the
  dagger bicategories with one object.
* `TauCeti.IsUnitary.bicategoryWhiskerLeft`, `TauCeti.IsUnitary.bicategoryWhiskerRight`: whiskerings
  of unitary 2-morphisms are unitary.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, for the C*-algebraic case.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti

open Bicategory

/-- Dagger compatibility of a bicategory with given daggers on its Hom categories: whiskering
commutes with taking daggers of 2-morphisms, and the associators and unitors are unitary. -/
class DaggerBicategory (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, DaggerCategory (a ⟶ b)] :
    Prop where
  /-- Left whiskering commutes with taking daggers. -/
  dagger_whiskerLeft : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    dagger (f ◁ η) = f ◁ dagger η
  /-- Right whiskering commutes with taking daggers. -/
  dagger_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    dagger (η ▷ h) = dagger η ▷ h
  /-- The associators are unitary. -/
  isUnitary_associator : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    IsUnitary (α_ f g h).hom
  /-- The left unitors are unitary. -/
  isUnitary_leftUnitor : ∀ {a b : B} (f : a ⟶ b), IsUnitary (λ_ f).hom
  /-- The right unitors are unitary. -/
  isUnitary_rightUnitor : ∀ {a b : B} (f : a ⟶ b), IsUnitary (ρ_ f).hom

namespace DaggerBicategory

attribute [simp, grind =] dagger_whiskerLeft dagger_whiskerRight
attribute [simp] isUnitary_associator isUnitary_leftUnitor isUnitary_rightUnitor

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, DaggerCategory (a ⟶ b)]
  [DaggerBicategory B] {a b c d : B}

/-- The dagger of an associator is its inverse. -/
@[simp, grind =] theorem dagger_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    dagger (α_ f g h).hom = (α_ f g h).inv :=
  (α_ f g h).dagger_hom_eq_inv_of_isUnitary (isUnitary_associator f g h)

/-- The dagger of an inverse associator is the associator. -/
@[simp, grind =] theorem dagger_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    dagger (α_ f g h).inv = (α_ f g h).hom := by
  rw [← dagger_associator_hom, dagger_dagger]

/-- The dagger of a left unitor is its inverse. -/
@[simp, grind =] theorem dagger_leftUnitor_hom (f : a ⟶ b) : dagger (λ_ f).hom = (λ_ f).inv :=
  (λ_ f).dagger_hom_eq_inv_of_isUnitary (isUnitary_leftUnitor f)

/-- The dagger of an inverse left unitor is the left unitor. -/
@[simp, grind =] theorem dagger_leftUnitor_inv (f : a ⟶ b) : dagger (λ_ f).inv = (λ_ f).hom := by
  rw [← dagger_leftUnitor_hom, dagger_dagger]

/-- The dagger of a right unitor is its inverse. -/
@[simp, grind =] theorem dagger_rightUnitor_hom (f : a ⟶ b) : dagger (ρ_ f).hom = (ρ_ f).inv :=
  (ρ_ f).dagger_hom_eq_inv_of_isUnitary (isUnitary_rightUnitor f)

/-- The dagger of an inverse right unitor is the right unitor. -/
@[simp, grind =] theorem dagger_rightUnitor_inv (f : a ⟶ b) : dagger (ρ_ f).inv = (ρ_ f).hom := by
  rw [← dagger_rightUnitor_hom, dagger_dagger]

/-- Inverse associators are unitary. -/
@[simp] theorem isUnitary_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    IsUnitary (α_ f g h).inv := by
  simpa using (isUnitary_associator f g h).dagger

/-- Inverse left unitors are unitary. -/
@[simp] theorem isUnitary_leftUnitor_inv (f : a ⟶ b) : IsUnitary (λ_ f).inv := by
  simpa using (isUnitary_leftUnitor f).dagger

/-- Inverse right unitors are unitary. -/
@[simp] theorem isUnitary_rightUnitor_inv (f : a ⟶ b) : IsUnitary (ρ_ f).inv := by
  simpa using (isUnitary_rightUnitor f).dagger

end DaggerBicategory

end TauCeti

namespace CategoryTheory

open TauCeti Bicategory

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, DaggerCategory (a ⟶ b)]
  [DaggerBicategory B] {a b c : B}

namespace Bicategory

/-- Whiskering with a 1-morphism on the left preserves daggers. -/
instance precomp_preservesDagger (c : B) (f : a ⟶ b) : (precomp c f).PreservesDagger where
  map_dagger η := (DaggerBicategory.dagger_whiskerLeft f η).symm

/-- Whiskering with a 1-morphism on the right preserves daggers. -/
instance postcomp_preservesDagger (a : B) (f : b ⟶ c) : (postcomp a f).PreservesDagger where
  map_dagger η := (DaggerBicategory.dagger_whiskerRight η f).symm

/-- The endomorphisms of an object of a dagger bicategory form a dagger monoidal category. -/
instance instDaggerMonoidalCategoryHom (b : B) : DaggerMonoidalCategory (b ⟶ b) where
  dagger_whiskerLeft f _ _ η := DaggerBicategory.dagger_whiskerLeft f η
  dagger_whiskerRight η f := DaggerBicategory.dagger_whiskerRight η f
  isUnitary_associator := DaggerBicategory.isUnitary_associator
  isUnitary_leftUnitor := DaggerBicategory.isUnitary_leftUnitor
  isUnitary_rightUnitor := DaggerBicategory.isUnitary_rightUnitor

end Bicategory

end Bicategory

namespace MonoidalSingleObj

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- The 2-morphisms of the one-object bicategory of a monoidal category with a dagger have the
daggers of that category. -/
instance instDaggerCategoryHom (a b : MonoidalSingleObj C) : DaggerCategory (a ⟶ b) :=
  inferInstanceAs (DaggerCategory C)

variable {C} in
/-- The dagger of a 2-morphism of `MonoidalSingleObj C` is its dagger in `C`. -/
theorem dagger_def {a b : MonoidalSingleObj C} {X Y : a ⟶ b} (f : X ⟶ Y) :
    dagger f = dagger (C := C) (X := X) (Y := Y) f := (rfl)

/-- The one-object bicategory of a dagger monoidal category is a dagger bicategory. -/
instance instDaggerBicategory [DaggerMonoidalCategory C] :
    DaggerBicategory (MonoidalSingleObj C) where
  dagger_whiskerLeft f _ _ η := DaggerMonoidalCategory.dagger_whiskerLeft (C := C) f η
  dagger_whiskerRight η f := DaggerMonoidalCategory.dagger_whiskerRight (C := C) η f
  isUnitary_associator := DaggerMonoidalCategory.isUnitary_associator (C := C)
  isUnitary_leftUnitor := DaggerMonoidalCategory.isUnitary_leftUnitor (C := C)
  isUnitary_rightUnitor := DaggerMonoidalCategory.isUnitary_rightUnitor (C := C)

/-- A monoidal category with a dagger is a dagger monoidal category exactly when its one-object
bicategory is a dagger bicategory. -/
@[simp]
theorem daggerBicategory_iff :
    DaggerBicategory (MonoidalSingleObj C) ↔ DaggerMonoidalCategory C :=
  ⟨fun h =>
    let s := MonoidalSingleObj.star C
    { dagger_whiskerLeft X _ _ f := h.dagger_whiskerLeft (a := s) (b := s) (c := s) X f
      dagger_whiskerRight f X := h.dagger_whiskerRight (a := s) (b := s) (c := s) f X
      isUnitary_associator := h.isUnitary_associator (a := s) (b := s) (c := s) (d := s)
      isUnitary_leftUnitor := h.isUnitary_leftUnitor (a := s) (b := s)
      isUnitary_rightUnitor := h.isUnitary_rightUnitor (a := s) (b := s) },
    fun _ => inferInstance⟩

end MonoidalSingleObj

end CategoryTheory

namespace TauCeti.IsUnitary

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, DaggerCategory (a ⟶ b)]
  [DaggerBicategory B] {a b c : B}

/-- Whiskering with a 1-morphism on the left preserves unitary 2-morphisms. -/
theorem bicategoryWhiskerLeft (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h} (hη : IsUnitary η) :
    IsUnitary (f ◁ η) :=
  (precomp c f).map_isUnitary hη

/-- Whiskering with a 1-morphism on the right preserves unitary 2-morphisms. -/
theorem bicategoryWhiskerRight {f g : a ⟶ b} {η : f ⟶ g} (hη : IsUnitary η) (h : b ⟶ c) :
    IsUnitary (η ▷ h) :=
  (postcomp a h).map_isUnitary hη

end TauCeti.IsUnitary
