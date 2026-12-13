/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Reflections of left orthogonal objects

Let `P` be a property of objects of a category with zero morphisms whose inclusion has a left
adjoint, the reflection. An object `X` with no nonzero map to an object satisfying `P` has zero
reflection (`CategoryTheory.ObjectProperty.isZero_ι_obj_reflector_obj_of_leftOrthogonal`): the
unit `X ⟶ ι(L X)` vanishes, and maps out of `ι(L X)` to objects satisfying `P` are determined by
their composite with it.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (P : ObjectProperty C) [Reflective P.ι]

/-- The reflection of an object that is left orthogonal to `P` is zero. -/
theorem isZero_ι_obj_reflector_obj_of_leftOrthogonal {X : C} (hX : P.leftOrthogonal X) :
    IsZero (P.ι.obj ((reflector P.ι).obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (unitCompPartialBijective X (P.ι.obj_mem_essImage ((reflector P.ι).obj X))).symm.injective
  rw [unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply, comp_zero]
  exact (Category.comp_id _).trans (hX _ ((reflector P.ι).obj X).property)

end CategoryTheory.ObjectProperty
