/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful

/-!
# Adjunctions in locally induced bicategories

Chosen composite comparisons transfer specified adjunctions between generating arrows and
their images in the ambient bicategory. The transfer preserves the full unit and counit data,
with the comparisons inserted at their boundaries. It is inverse to Mathlib's action of the
inclusion pseudofunctor on adjunctions.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7.
-/

public section

universe w v u u' v'

namespace TauCeti.BicategoryInductionData

open CategoryTheory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {O : Type u'} {H : Quiver.{v'} O}
  (I : BicategoryInductionData B O H) {a b : I.Obj} {f : a ⟶ b} {g : b ⟶ a}

/-- Lift an adjunction between the images of two generators to the induced bicategory. -/
def liftAdjunction (adj : I.map f ⊣ I.map g) : f ⊣ g :=
  I.inclusion.liftAdjunction
    (fun a b ↦ fullyFaithfulInducedFunctor (fun f : a ⟶ b ↦ I.map f)) adj

/-- The lifted unit inserts the chosen identity comparison and reverses the composite
comparison. -/
@[simp]
theorem liftAdjunction_unit_hom (adj : I.map f ⊣ I.map g) :
    (I.liftAdjunction adj).unit.hom =
      (I.mapUnit a.obj).hom ≫ adj.unit ≫ (I.mapMul f g).inv :=
  I.inclusion.map₂_liftAdjunction_unit _ adj

/-- The lifted counit inserts the composite comparison and reverses the identity comparison. -/
@[simp]
theorem liftAdjunction_counit_hom (adj : I.map f ⊣ I.map g) :
    (I.liftAdjunction adj).counit.hom =
      (I.mapMul g f).hom ≫ adj.counit ≫ (I.mapUnit b.obj).inv :=
  I.inclusion.map₂_liftAdjunction_counit _ adj

/-- Mapping a lifted adjunction recovers its specified ambient unit and counit. -/
@[simp]
theorem mapAdjunction_liftAdjunction (adj : I.map f ⊣ I.map g) :
    I.inclusion.mapAdjunction (I.liftAdjunction adj) = adj :=
  I.inclusion.mapAdjunction_liftAdjunction _ adj

/-- Lifting the image of an adjunction recovers the full specified adjunction. -/
@[simp]
theorem liftAdjunction_mapAdjunction (adj : f ⊣ g) :
    I.liftAdjunction (I.inclusion.mapAdjunction adj) = adj :=
  I.inclusion.liftAdjunction_mapAdjunction _ adj

/-- Specified adjunctions between generators are equivalent to specified adjunctions between
their images in the ambient bicategory. The forward map is Mathlib's action of the inclusion
pseudofunctor, and the inverse conjugates the unit and counit by the chosen comparisons. -/
def adjunctionEquiv : (f ⊣ g) ≃ (I.map f ⊣ I.map g) :=
  I.inclusion.adjunctionEquiv
    (fun a b ↦ fullyFaithfulInducedFunctor (fun f : a ⟶ b ↦ I.map f))

@[simp]
theorem adjunctionEquiv_apply (adj : f ⊣ g) :
    I.adjunctionEquiv adj = I.inclusion.mapAdjunction adj :=
  I.inclusion.adjunctionEquiv_apply _ adj

@[simp]
theorem adjunctionEquiv_symm_apply (adj : I.map f ⊣ I.map g) :
    I.adjunctionEquiv.symm adj = I.liftAdjunction adj :=
  I.inclusion.adjunctionEquiv_symm_apply _ adj

end TauCeti.BicategoryInductionData
