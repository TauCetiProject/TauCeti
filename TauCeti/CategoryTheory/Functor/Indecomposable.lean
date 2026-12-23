/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Transfer
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Reflecting indecomposability through a functor

A functor preserving zero morphisms and binary biproducts reflects indecomposability at an
object if it reflects zero objects on that object's retracts. This local condition is useful
for quotient functors: a quotient can kill many objects while killing no nonzero summand of
the particular object under consideration.

A fully faithful functor between preadditive categories with binary biproducts is additive and
reflects zero objects, so it reflects indecomposability. It also preserves it, if idempotents split
in the source (`CategoryTheory.Functor.indecomposable_obj_iff`). The inclusion of a full subcategory
is an example.
-/

public section

namespace CategoryTheory.Functor

open Limits

universe u v u' v'

section HasZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]

/-- A functor preserving zero morphisms and binary biproducts reflects indecomposability at `X`
if every retract of `X` whose image is zero is itself zero. -/
theorem indecomposable_of_indecomposable_obj_of_reflects_isZero_retract (F : C ⥤ D)
    [PreservesZeroMorphisms F] [PreservesBinaryBiproducts F] {X : C}
    (hX : Indecomposable (F.obj X))
    (hF : ∀ {Y : C}, Retract Y X → IsZero (F.obj Y) → IsZero Y) :
    Indecomposable X :=
  ⟨fun h0 ↦ hX.1 (F.map_isZero h0), fun Y Z e ↦
    (hX.2 _ _ (F.mapIso e ≪≫ F.mapBiprod Y Z)).imp
      (hF ((BinaryBiproduct.bicone Y Z).retract_left.trans e.symm.retract))
      (hF ((BinaryBiproduct.bicone Y Z).retract_right.trans e.symm.retract))⟩

end HasZeroMorphisms

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [IsIdempotentComplete C] {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]

/-- **A fully faithful functor preserves and reflects indecomposability** between preadditive
categories with binary biproducts, if idempotents split in its source. -/
theorem indecomposable_obj_iff (F : C ⥤ D) [F.Full] [F.Faithful] {X : C} :
    Indecomposable (F.obj X) ↔ Indecomposable X := by
  have hF := FullyFaithful.ofFullyFaithful F
  -- `F` is additive for the preadditive structure it induces on `C`, and `C` has only one
  have : F.Additive := Subsingleton.elim (Preadditive.ofFullyFaithful hF) ‹Preadditive C› ▸
    hF.additive_ofFullyFaithful
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  exact ⟨fun h ↦ F.indecomposable_of_indecomposable_obj_of_reflects_isZero_retract h
      fun _ ↦ IsZero.of_full_of_faithful_of_isZero F _,
    fun h ↦ F.indecomposable_obj_of_map_bijective h (hF.map_bijective X X)⟩

end Preadditive

end CategoryTheory.Functor
