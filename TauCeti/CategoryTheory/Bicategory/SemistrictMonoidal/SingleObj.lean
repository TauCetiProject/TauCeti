/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Basic

/-!
# One-object semistrict monoidal 2-categories from braidings

A braided monoidal category `C` whose one-object bicategory `MonoidalSingleObj C` is strict
(a strict braided monoidal category) is a semistrict monoidal 2-category with one object.
Tensoring by the object is the identity on 1- and 2-morphisms, and the tensorator of
`f` and `g` is the braiding `β_ g f : g ⊗ f ≅ f ⊗ g`, since composition of 1-morphisms
in `MonoidalSingleObj C` is the tensor product of `C`. Its naturality is the naturality of the
braiding, and its compatibility with composition in either variable is a hexagon identity.

## References

* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1.
-/

public section

universe v u

namespace TauCeti.SemistrictMonoidal

open CategoryTheory MonoidalCategory Bicategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Bicategory.Strict (MonoidalSingleObj C)]

/-- A strict braided monoidal category is a one-object semistrict monoidal 2-category, with the
braiding as tensorator. -/
instance monoidalSingleObj : SemistrictMonoidal (MonoidalSingleObj C) where
  toStrict := ‹_›
  tensorObj _ _ := MonoidalSingleObj.star C
  tensorUnit := MonoidalSingleObj.star C
  tensorLeftMap _ _ _ g := g
  tensorRightMap f _ := f
  tensorLeftMap₂ _ _ _ _ _ η := η
  tensorRightMap₂ η _ := η
  tensorator f g := β_ g f
  tensorObj_assoc _ _ _ := rfl
  tensorUnit_tensorObj _ := rfl
  tensorObj_tensorUnit _ := rfl
  tensorLeftMap_tensorUnit := by intros; rfl
  tensorLeftMap₂_tensorUnit := by intros; rfl
  tensorRightMap_tensorUnit := by intros; rfl
  tensorRightMap₂_tensorUnit := by intros; rfl
  tensorLeftMap_tensorObj := by intros; rfl
  tensorLeftMap₂_tensorObj := by intros; rfl
  tensorLeftMap_tensorRightMap := by intros; rfl
  tensorLeftMap₂_tensorRightMap₂ := by intros; rfl
  tensorRightMap_tensorObj := by intros; rfl
  tensorRightMap₂_tensorObj := by intros; rfl
  tensorator_hom_naturality_left := by
    intros
    exact BraidedCategory.braiding_naturality_right (C := C) _ _
  tensorator_hom_naturality_right := by
    intros
    exact BraidedCategory.braiding_naturality_left (C := C) _ _
  tensorator_hom_comp_left := by
    intros
    simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
    exact BraidedCategory.braiding_tensor_right_hom (C := C) _ _ _
  tensorator_hom_comp_right := by
    intros
    simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
    exact BraidedCategory.braiding_tensor_left_hom (C := C) _ _ _
  tensorator_hom_tensorLeftMap := by intros; rfl
  tensorator_hom_tensorRightMap_left := by intros; rfl
  tensorator_hom_tensorRightMap_right := by intros; rfl

variable {C}

@[simp]
theorem tensorObj_monoidalSingleObj (a b : MonoidalSingleObj C) :
    tensorObj a b = MonoidalSingleObj.star C :=
  (rfl)

@[simp]
theorem tensorUnit_monoidalSingleObj :
    tensorUnit (B := MonoidalSingleObj C) = MonoidalSingleObj.star C :=
  (rfl)

@[simp]
theorem tensorLeftMap_monoidalSingleObj (s : MonoidalSingleObj C)
    {t t' : MonoidalSingleObj C} (g : t ⟶ t') : tensorLeftMap s g = g :=
  (rfl)

@[simp]
theorem tensorRightMap_monoidalSingleObj {s s' : MonoidalSingleObj C}
    (f : s ⟶ s') (t : MonoidalSingleObj C) : tensorRightMap f t = f :=
  (rfl)

@[simp]
theorem tensorLeftMap₂_monoidalSingleObj (s : MonoidalSingleObj C)
    {t t' : MonoidalSingleObj C} {g g' : t ⟶ t'} (η : g ⟶ g') :
    tensorLeftMap₂ s η = η :=
  (rfl)

@[simp]
theorem tensorRightMap₂_monoidalSingleObj {s s' : MonoidalSingleObj C}
    {f f' : s ⟶ s'} (η : f ⟶ f') (t : MonoidalSingleObj C) :
    tensorRightMap₂ η t = η :=
  (rfl)

/-- The tensorator of the one-object semistrict monoidal 2-category of a strict braided monoidal
category is the braiding. -/
@[simp]
theorem tensorator_monoidalSingleObj {a b c d : MonoidalSingleObj C} (f : a ⟶ b) (g : c ⟶ d) :
    tensorator f g = β_ (g : C) (f : C) :=
  rfl

end TauCeti.SemistrictMonoidal
