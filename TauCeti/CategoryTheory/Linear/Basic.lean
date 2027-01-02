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

Taking opposites is a linear equivalence from the morphisms `X ⟶ Y` to the morphisms
`op Y ⟶ op X` of the opposite category (`CategoryTheory.Linear.opLinearEquiv`).

Multiplying a morphism by a unit of the scalars does not change whether it is an isomorphism
(`Units.isIso_smul_iff`).
-/

public section

open CategoryTheory Opposite TensorProduct

namespace Units

variable {R C : Type*} [Semiring R] [Category C] [Preadditive C] [Linear R C] (u : Rˣ) {X Y : C}
  (f : X ⟶ Y)

/-- A unit multiple of an isomorphism is an isomorphism. -/
instance isIso_smul [IsIso f] : IsIso (u • f) :=
  ⟨u⁻¹ • CategoryTheory.inv f,
    by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul],
    by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]⟩

/-- The inverse of a unit multiple of an isomorphism. -/
@[simp]
theorem inv_smul [IsIso f] : CategoryTheory.inv (u • f) = u⁻¹ • CategoryTheory.inv f :=
  IsIso.inv_eq_of_hom_inv_id <| by
    simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]

/-- A unit multiple of a morphism is an isomorphism exactly when the morphism is. -/
@[simp]
theorem isIso_smul_iff : IsIso (u • f) ↔ IsIso f :=
  ⟨fun _ ↦ by rw [← inv_smul_smul u f]; infer_instance, fun _ ↦ inferInstance⟩

end Units

namespace CategoryTheory.Linear

variable {S : Type*} [CommSemiring S] {C : Type*} [Category C] [Preadditive C] [Linear S C]

/-- The tensor-product lift of linear composition sends `f ⊗ₜ g` to `f ≫ g`. -/
theorem lift_comp_tmul {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TensorProduct.lift (Linear.comp (S := S) X Y Z) (f ⊗ₜ[S] g) = f ≫ g := by
  rw [TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply]

section Opposite

variable (R : Type*) [Semiring R] {C : Type*} [Category C] [Preadditive C] [Linear R C]

/-- The morphisms `X ⟶ Y` of `C` are the morphisms `op Y ⟶ op X` of `Cᵒᵖ`, as a linear equivalence
with underlying map `Quiver.Hom.op`. -/
def opLinearEquiv (X Y : C) : (X ⟶ Y) ≃ₗ[R] (op Y ⟶ op X) where
  __ := Quiver.Hom.opEquiv
  map_add' _ _ := op_add _ _ _
  map_smul' _ _ := Linear.op_smul _ _

@[simp]
theorem opLinearEquiv_apply {X Y : C} (f : X ⟶ Y) : opLinearEquiv R X Y f = f.op := (rfl)

@[simp]
theorem opLinearEquiv_symm_apply {X Y : C} (f : op Y ⟶ op X) :
    (opLinearEquiv R X Y).symm f = f.unop := (rfl)

end Opposite

end CategoryTheory.Linear
