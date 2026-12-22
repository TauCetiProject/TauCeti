/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Whiskering of zero morphisms

The zero preservation law for a right tensoring functor also applies in whiskering notation.
Likewise, left whiskering sends zero to zero when tensoring on the right preserves zero
morphisms.
-/

public section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TauCeti

/-- Right whiskering by an object preserves zero maps whenever its tensor functor does. -/
@[simp]
theorem zero_whiskerRight_of_preservesZeroMorphisms {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] (X : C) [(tensorRight X).PreservesZeroMorphisms]
    {Y Z : C} : (0 : Y ⟶ Z) ▷ X = 0 :=
  -- The map of tensorRight X is definitionally right whiskering by X.
  (tensorRight X).map_zero _ _

/-- Whiskering on the left by an object sends zero to zero when tensoring on the right preserves
zero morphisms. -/
@[simp]
theorem whiskerLeft_zero_of_preservesZeroMorphisms {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] [(tensoringRight C).PreservesZeroMorphisms] (X : C)
    {Y Z : C} : X ◁ (0 : Y ⟶ Z) = 0 := by
  have h := congr_app ((tensoringRight C).map_zero Y Z) X
  simpa only [Functor.flip_map_app, curriedTensor_obj_map, zero_app] using h

end TauCeti
