/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Central 2-rings and homogeneous multiplicative systems

A *central 2-ring* of a monoidal category `C` is a full subcategory `R` of invertible objects that
contains the unit and is closed under tensor products and inverses. It is a many-object version of
the central ring `End (𝟙_ C)`, which is the case where the objects of `R` are isomorphic to the
unit. A *homogeneous multiplicative system* `S` in `R` is a class of morphisms between objects of
`R` that contains the isomorphisms and is closed under composition and under tensor products with
objects of `R`.

The localization of `R` at `S` is described in
`TauCeti.CategoryTheory.Localization.Monoidal.CentralTwoRing`.

## Main definitions

* `CategoryTheory.ObjectProperty.IsCentralTwoRing`: central 2-rings.
* `CategoryTheory.MorphismProperty.IsHomogeneousMultiplicativeSystem`: homogeneous multiplicative
  systems.

## References

* I. Dell'Ambrogio, G. Stevenson, *Even more spectra: tensor triangular comparison maps via graded
  commutative 2-rings*, Appl. Categ. Structures 22 (2014), Definitions 2.27 and 3.1 and Example 3.2.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A class `R` of objects is a *central 2-ring* if it contains the unit and is closed under tensor
products, and if every object of `R` has an inverse in `R`
(Dell'Ambrogio–Stevenson 2014, Definition 3.1). -/
class ObjectProperty.IsCentralTwoRing (R : ObjectProperty C) : Prop extends R.IsMonoidal where
  /-- Every object has an inverse in the class. -/
  exists_tensorIso {X : C} : R X → ∃ Y, R Y ∧ Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

/-- The objects of a central 2-ring are invertible. -/
lemma ObjectProperty.IsCentralTwoRing.isInvertible {R : ObjectProperty C} [R.IsCentralTwoRing]
    {X : C} (hX : R X) : IsInvertible X := by
  obtain ⟨Y, -, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_tensorIso hX
  exact .of_tensorIso e₁ e₂

/-- The invertible objects form a central 2-ring, the largest one
(Dell'Ambrogio–Stevenson 2014, Example 3.2). -/
instance : ObjectProperty.IsCentralTwoRing fun X : C ↦ IsInvertible X where
  prop_unit := .tensorUnit
  prop_tensor _ _ _ _ := .tensorObj
  exists_tensorIso {X} _ := by
    obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
    exact ⟨Y, .of_tensorIso e₂ e₁, ⟨e₁⟩, ⟨e₂⟩⟩

namespace MorphismProperty

/-- A *homogeneous multiplicative system* in a class `R` of objects is a class of morphisms between
objects of `R` that contains the isomorphisms and is closed under composition and under tensor
products with objects of `R` (Dell'Ambrogio–Stevenson 2014, Definition 2.27). -/
structure IsHomogeneousMultiplicativeSystem (S : MorphismProperty C) (R : ObjectProperty C) :
    Prop where
  /-- The members start at objects of `R`. -/
  prop_source {X Y : C} (f : X ⟶ Y) : S f → R X
  /-- The members end at objects of `R`. -/
  prop_target {X Y : C} (f : X ⟶ Y) : S f → R Y
  /-- The isomorphisms between objects of `R` are members. -/
  of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : R X → R Y → S f
  /-- The class is closed under composition. -/
  comp_mem {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : S f → S g → S (f ≫ g)
  /-- The class is closed under tensoring with objects of `R` on the left. -/
  whiskerLeft_mem {X Y Z : C} (f : Y ⟶ Z) : R X → S f → S (X ◁ f)
  /-- The class is closed under tensoring with objects of `R` on the right. -/
  whiskerRight_mem {X Y Z : C} (f : X ⟶ Y) : S f → R Z → S (f ▷ Z)

end MorphismProperty

end CategoryTheory
