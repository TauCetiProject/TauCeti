/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Composition in a linear category through the tensor product

Composition `Linear.comp` in an `S`-linear category is bilinear, so it lifts to the tensor
product of morphism modules. This file records how the lift acts on pure tensors.
-/

public section

open TensorProduct

namespace CategoryTheory.Linear

variable {S : Type*} [CommSemiring S] {C : Type*} [Category C] [Preadditive C] [Linear S C]

/-- The tensor-product lift of linear composition sends `f ⊗ₜ g` to `f ≫ g`. -/
@[simp]
theorem lift_comp_tmul {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TensorProduct.lift (Linear.comp (S := S) X Y Z) (f ⊗ₜ[S] g) = f ≫ g := by
  rw [TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply]

end CategoryTheory.Linear
