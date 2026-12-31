/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Scalars and composition in a linear category

Composition `Linear.comp` in an `S`-linear category is bilinear, so it lifts to the tensor
product of morphism modules. This file records how the lift acts on pure tensors.

Multiplying a morphism by a unit of the scalars does not change whether it is an isomorphism
(`CategoryTheory.Linear.isIso_units_smul_iff`).
-/

public section

open TensorProduct

namespace CategoryTheory.Linear

variable {C : Type*} [Category C] [Preadditive C]

section Units

variable {R : Type*} [Semiring R] [Linear R C] (u : Rˣ) {X Y : C} (f : X ⟶ Y)

/-- A unit multiple of an isomorphism is an isomorphism. -/
instance isIso_units_smul [IsIso f] : IsIso (u • f) :=
  ⟨u⁻¹ • inv f, by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul],
    by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]⟩

/-- The inverse of a unit multiple of an isomorphism. -/
@[simp]
theorem inv_units_smul [IsIso f] : inv (u • f) = u⁻¹ • inv f :=
  IsIso.inv_eq_of_hom_inv_id <| by
    simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]

/-- A unit multiple of a morphism is an isomorphism exactly when the morphism is. -/
@[simp]
theorem isIso_units_smul_iff : IsIso (u • f) ↔ IsIso f :=
  ⟨fun _ ↦ by rw [← inv_smul_smul u f]; infer_instance, fun _ ↦ inferInstance⟩

end Units

variable {S : Type*} [CommSemiring S] [Linear S C]

/-- The tensor-product lift of linear composition sends `f ⊗ₜ g` to `f ≫ g`. -/
theorem lift_comp_tmul {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TensorProduct.lift (Linear.comp (S := S) X Y Z) (f ⊗ₜ[S] g) = f ≫ g := by
  rw [TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply]

end CategoryTheory.Linear
