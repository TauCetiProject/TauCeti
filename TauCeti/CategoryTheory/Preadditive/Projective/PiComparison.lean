/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Maps from projective objects to the cokernel of a product comparison map

Let `F` be a full functor and `X` an object with `F.obj X` projective. Then every map from `F.obj X`
to the cokernel of the comparison map `F.obj (∏ᶜ M) ⟶ ∏ᶜ fun i ↦ F.obj (M i)` is zero
(`CategoryTheory.hom_cokernel_piComparison_eq_zero`): it lifts to the product, and the lift factors
through the comparison map since `F` is full.

For the discrete module functor to light condensed modules, this shows that the discrete module `R`
does not detect the difference between a product of discrete modules and the discrete module on the
product.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

/-- Let `F` be a full functor and `X` an object with `F.obj X` projective. Then every map from
`F.obj X` to the cokernel of the comparison map from `F.obj (∏ᶜ M)` to the product of the objects
`F.obj (M i)` is zero. -/
theorem hom_cokernel_piComparison_eq_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms D] {F : C ⥤ D} [F.Full] {ι : Type*} {M : ι → C} [HasProduct M]
    [HasProduct fun i ↦ F.obj (M i)] [HasCokernel (piComparison F M)] {X : C}
    [Projective (F.obj X)] (g : F.obj X ⟶ cokernel (piComparison F M)) : g = 0 := by
  -- Lift `g` to the product, as `F.obj X` is projective. Since `F` is full, the lift factors
  -- through the comparison map.
  obtain ⟨g', rfl⟩ : ∃ g', g' ≫ cokernel.π _ = g := ⟨_, Projective.factorThru_comp _ _⟩
  have hg' : F.map (Pi.lift fun i ↦ F.preimage (g' ≫ Pi.π _ i)) ≫ piComparison F M = g' := by
    rw [map_lift_piComparison]
    exact Pi.hom_ext _ _ fun i ↦ by rw [Pi.lift_comp_π, Functor.map_preimage]
  rw [← hg', Category.assoc, cokernel.condition, comp_zero]

end CategoryTheory
