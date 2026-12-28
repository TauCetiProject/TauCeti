/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# The biproduct as a functor

If a category `C` has biproducts indexed by `I`, then the biproduct is a functor from the category
of families `I → C` to `C`. On morphisms it is `CategoryTheory.Limits.biproduct.map`.

## Main definitions

* `CategoryTheory.Limits.biproduct.functor`: the functor `(I → C) ⥤ C` with `f ↦ ⨁ f`.
-/

public section

namespace CategoryTheory.Limits.biproduct

variable (I C : Type*) [Category* C] [HasZeroMorphisms C] [HasBiproductsOfShape I C]

/-- The functor that sends a family of objects indexed by `I` to its biproduct. -/
@[expose, implicit_reducible]
noncomputable def functor : (I → C) ⥤ C where
  obj f := ⨁ f
  map g := biproduct.map g
  map_id f := biproduct.hom_ext _ _ fun i ↦ by
    rw [biproduct.map_π, Category.id_comp, Pi.id_apply, Category.comp_id]
  map_comp g h := biproduct.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, biproduct.map_π, biproduct.map_π, biproduct.map_π_assoc, Pi.comp_apply]

variable {I C}

@[simp]
lemma functor_obj (f : I → C) : (functor I C).obj f = ⨁ f := (rfl)

@[simp]
lemma functor_map {f g : I → C} (h : f ⟶ g) : (functor I C).map h = biproduct.map h := (rfl)

end CategoryTheory.Limits.biproduct
