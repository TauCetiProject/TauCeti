/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Morphisms out of a tensor product with the unit

Let `U` be an object isomorphic to the tensor unit of a monoidal category that is linear over a
semiring `R`. The morphisms out of `U ⊗ X` and out of `X ⊗ U` are the morphisms out of `X`, by
composition with the unitor. This file gives the two linear equivalences. The tensor product need
not be additive.

## Main definitions

* `CategoryTheory.MonoidalCategory.unitTensorHomEquiv`: morphisms out of `U ⊗ X`.
* `CategoryTheory.MonoidalCategory.tensorUnitHomEquiv`: morphisms out of `X ⊗ U`.
-/

public section

noncomputable section

namespace CategoryTheory.MonoidalCategory

variable (R : Type*) [Semiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] {U : C}

/-- Morphisms out of `U ⊗ X` are the morphisms out of `X`, if `U` is isomorphic to the tensor
unit. -/
def unitTensorHomEquiv (e : 𝟙_ C ≅ U) (X Y : C) : (X ⟶ Y) ≃ₗ[R] (U ⊗ X ⟶ Y) :=
  Linear.homCongr R ((λ_ X).symm ≪≫ whiskerRightIso e X) (Iso.refl Y)

@[simp]
theorem unitTensorHomEquiv_apply (e : 𝟙_ C ≅ U) {X Y : C} (f : X ⟶ Y) :
    unitTensorHomEquiv R e X Y f = e.inv ▷ X ≫ (λ_ X).hom ≫ f := by
  simp [unitTensorHomEquiv, Linear.homCongr_apply]

@[simp]
theorem unitTensorHomEquiv_symm_apply (e : 𝟙_ C ≅ U) {X Y : C} (f : U ⊗ X ⟶ Y) :
    (unitTensorHomEquiv R e X Y).symm f = (λ_ X).inv ≫ e.hom ▷ X ≫ f := by
  simp [unitTensorHomEquiv, Linear.homCongr_symm_apply]

/-- Morphisms out of `X ⊗ U` are the morphisms out of `X`, if `U` is isomorphic to the tensor
unit. -/
def tensorUnitHomEquiv (e : 𝟙_ C ≅ U) (X Y : C) : (X ⟶ Y) ≃ₗ[R] (X ⊗ U ⟶ Y) :=
  Linear.homCongr R ((ρ_ X).symm ≪≫ whiskerLeftIso X e) (Iso.refl Y)

@[simp]
theorem tensorUnitHomEquiv_apply (e : 𝟙_ C ≅ U) {X Y : C} (f : X ⟶ Y) :
    tensorUnitHomEquiv R e X Y f = X ◁ e.inv ≫ (ρ_ X).hom ≫ f := by
  simp [tensorUnitHomEquiv, Linear.homCongr_apply]

@[simp]
theorem tensorUnitHomEquiv_symm_apply (e : 𝟙_ C ≅ U) {X Y : C} (f : X ⊗ U ⟶ Y) :
    (tensorUnitHomEquiv R e X Y).symm f = (ρ_ X).inv ≫ X ◁ e.hom ≫ f := by
  simp [tensorUnitHomEquiv, Linear.homCongr_symm_apply]

end CategoryTheory.MonoidalCategory
