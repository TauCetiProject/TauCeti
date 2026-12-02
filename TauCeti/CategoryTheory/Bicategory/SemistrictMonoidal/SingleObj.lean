/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.BraidExponent

/-!
# One-object semistrict monoidal 2-categories from braidings

A braided monoidal category `C` whose one-object bicategory `MonoidalSingleObj C` is strict
(a strict braided monoidal category) is a semistrict monoidal 2-category with one object.
Tensoring by the object is the identity on 1- and 2-morphisms, and the tensorator of
`f` and `g` is the braiding `β_ g f : g ⊗ f ≅ f ⊗ g`, since composition of 1-morphisms
in `MonoidalSingleObj C` is the tensor product of `C`. Its naturality is the naturality of the
braiding, and its compatibility with composition in either variable is a hexagon identity.

In particular the tensorator of a semistrict monoidal 2-category need not be an equality
2-morphism. For braids modulo exponent sum (`TauCeti.BraidExponent`) the tensorator of `f` and `g`
has exponent `g * f`, its inverse exponent `-(g * f)`, and
`TauCeti.BraidExponent.tensorator_hom_ne_eqToHom` shows that it is not an equality 2-morphism as
soon as both strand bundles are nonempty.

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

/-- The tensorator of the one-object semistrict monoidal 2-category of a strict braided monoidal
category is the braiding. -/
@[simp]
theorem tensorator_monoidalSingleObj {a b c d : MonoidalSingleObj C} (f : a ⟶ b) (g : c ⟶ d) :
    tensorator f g = β_ (g : C) (f : C) :=
  rfl

end TauCeti.SemistrictMonoidal

namespace TauCeti.BraidExponent

open CategoryTheory SemistrictMonoidal

variable {a b c d : MonoidalSingleObj BraidExponent}

/-- In the one-object semistrict monoidal 2-category of braids modulo exponent sum, the tensorator
of `f` and `g` is the positive braid of `g` past `f`, with one crossing for each pair of
strands. -/
theorem tensorator_hom_exponent (f : a ⟶ b) (g : c ⟶ d) :
    Hom.exponent (tensorator f g).hom = BraidExponent.strands g * BraidExponent.strands f :=
  rfl

/-- The inverse tensorator is the negative braid of `g` past `f`. -/
theorem tensorator_inv_exponent (f : a ⟶ b) (g : c ⟶ d) :
    Hom.exponent (tensorator f g).inv = -(BraidExponent.strands g * BraidExponent.strands f) :=
  rfl

/-- Semistrictness does not make the tensorator an identity: in the one-object semistrict monoidal
2-category of braids modulo exponent sum, the tensorator of two nonempty strand bundles is not an
equality 2-morphism. -/
theorem tensorator_hom_ne_eqToHom (f : a ⟶ b) (g : c ⟶ d) (hf : BraidExponent.strands f ≠ 0)
    (hg : BraidExponent.strands g ≠ 0) (h) : (tensorator f g).hom ≠ eqToHom h := by
  intro he
  have := congr_arg Hom.exponent he
  rw [tensorator_hom_exponent, eqToHom_exponent_monoidalSingleObj] at this
  simp_all

end TauCeti.BraidExponent
