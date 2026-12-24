/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Subfunctors lifted to a larger universe

For a subfunctor `U` of `F : C ⥤ Type v`, `U.ulift` is the subfunctor of
`F ⋙ uliftFunctor.{w}` of the elements whose underlying element lies in `U`. It preserves and
reflects the order and commutes with binary meets and joins.
-/

public section

universe w v

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {F : C ⥤ Type v}

/-- A subfunctor of `F`, as a subfunctor of `F ⋙ uliftFunctor`. -/
@[expose]
def ulift (U : Subfunctor F) : Subfunctor (F ⋙ uliftFunctor.{w}) where
  obj X := {x | x.down ∈ U.obj X}
  map f _ hx := U.map f hx

/-- An element lies in `U.ulift` exactly when its underlying element lies in `U`. -/
@[simp]
theorem mem_ulift_obj_iff (U : Subfunctor F) {X : C} (x : ULift.{w} (F.obj X)) :
    x ∈ (U.ulift.{w}).obj X ↔ x.down ∈ U.obj X :=
  Iff.rfl

/-- Lifting subfunctors to a larger universe preserves and reflects the order. -/
@[simp]
theorem ulift_le_ulift_iff {U V : Subfunctor F} : U.ulift.{w} ≤ V.ulift.{w} ↔ U ≤ V :=
  ⟨fun h X x hx ↦ h X (a := ULift.up x) hx, fun h X _ hx ↦ h X hx⟩

/-- Lifting subfunctors to a larger universe is monotone. -/
theorem ulift_mono : Monotone (ulift.{w} (F := F)) :=
  fun _ _ ↦ ulift_le_ulift_iff.2

/-- Lifting subfunctors to a larger universe commutes with meets. -/
@[simp]
theorem ulift_inf (U V : Subfunctor F) : (U ⊓ V).ulift.{w} = U.ulift ⊓ V.ulift :=
  rfl

/-- Lifting subfunctors to a larger universe commutes with joins. -/
@[simp]
theorem ulift_sup (U V : Subfunctor F) : (U ⊔ V).ulift.{w} = U.ulift ⊔ V.ulift :=
  rfl

end CategoryTheory.Subfunctor


