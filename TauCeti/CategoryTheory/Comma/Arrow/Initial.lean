/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Arrows from an initial object

Each object gives an arrow from the initial object, functorially in the target.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory

universe v u

variable (C : Type u) [Category.{v} C] [HasInitial C]

/-- Send each object to the unique arrow from the initial object. -/
-- Expose the object and map projections for dependent uses in factorizations.
@[expose]
noncomputable def initialArrow : C ⥤ Arrow C where
  obj X := Arrow.mk (initial.to X)
  map f := Arrow.homMk (𝟙 _) f (initialIsInitial.hom_ext _ _)
  map_comp f g := by ext <;> simp

@[simp]
lemma initialArrow_obj (X : C) : (initialArrow C).obj X = Arrow.mk (initial.to X) := rfl

@[simp]
lemma initialArrow_map {X Y : C} (f : X ⟶ Y) :
    (initialArrow C).map f =
      Arrow.homMk (f := Arrow.mk (initial.to X)) (g := Arrow.mk (initial.to Y))
        (𝟙 _) f (initialIsInitial.hom_ext _ _) := rfl

end CategoryTheory
