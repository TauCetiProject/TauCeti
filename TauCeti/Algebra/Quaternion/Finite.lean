/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ModuleEquivalence

/-!
# Finite Hamilton modules and quaternionic spaces

For a left Hamilton module, `ModuleCat.finite_restrictHamilton_iff`
identifies finite dimension after complex restriction with finite generation
over the Hamilton quaternions. Thus `TauCeti.QuaternionicSpace.fgModuleEquivalence`
restricts the correspondence on both objects and morphisms to finite dimensions.
Its defining equality `fgModuleEquivalence_def` identifies the inherited unit and counit.
For the extension in the other direction, `finite_toHamiltonModule_iff` gives the same criterion.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.5, for the real place.
* `TauCeti.QuaternionicSpace.moduleEquivalence` for the unrestricted correspondence.
-/

public noncomputable section

open CategoryTheory Quaternion TauCeti

universe u

/-- Scalar restriction from the Hamilton quaternions to the complex numbers
preserves and reflects finite generation. -/
@[simp] theorem ModuleCat.finite_restrictHamilton_iff (M : ModuleCat ℍ) :
    Module.Finite ℂ M.restrictHamiltonObj.space ↔ Module.Finite ℍ M := by
  rw [M.restrictHamiltonObj_space]
  exact ofComplex.toRingHom.finite_restrictScalars_iff_of_finite
    TauCeti.Quaternion.finite_ofComplex M

namespace TauCeti.QuaternionicSpace

/-- The Hamilton module of a quaternionic space is finitely generated exactly when the
underlying complex space is finite-dimensional. -/
@[simp] theorem finite_toHamiltonModule_iff (X : QuaternionicSpace.{u}) :
    Module.Finite ℍ X.toHamiltonModule ↔ Module.Finite ℂ X.space := by
  rw [← ModuleCat.finite_restrictHamilton_iff, ← ModuleCat.restrictHamilton_obj,
    ← ConjLinearSpace.isFG_iff, ← ConjLinearSpace.isFG_iff]
  exact (ConjLinearSpace.isFG (-1)).prop_iff_of_iso X.restrictHamiltonIso

/-- The finite quaternionic spaces pull back to the finite Hamilton modules. -/
-- Keep this for explicit restriction. Simp already rewrites moduleEquivalence.functor.
theorem isFG_inverseImage_moduleEquivalence :
    (ConjLinearSpace.isFG.{u} (-1)).inverseImage moduleEquivalence.functor =
      ModuleCat.isFG ℍ := by
  funext M
  apply propext
  rw [ObjectProperty.prop_inverseImage_iff, moduleEquivalence_functor,
    ModuleCat.restrictHamilton_obj, ConjLinearSpace.isFG_iff, ModuleCat.isFG_iff]
  exact M.finite_restrictHamilton_iff

/-- Finite left Hamilton modules correspond to finite-dimensional complex spaces
with a conjugate-linear square root of minus the identity. -/
def fgModuleEquivalence :
    FGModuleCat.{u} ℍ ≌ (ConjLinearSpace.isFG.{u} (-1)).FullSubcategory :=
  moduleEquivalence.congrFullSubcategory isFG_inverseImage_moduleEquivalence

/-- The equivalence, including its unit and counit, is the full subcategory restriction. -/
theorem fgModuleEquivalence_def :
    fgModuleEquivalence.{u} =
      moduleEquivalence.congrFullSubcategory isFG_inverseImage_moduleEquivalence := (rfl)

/-- Forgetting finiteness after the forward functor gives restriction of scalars,
on objects and on maps. -/
@[simp] theorem fgModuleEquivalence_functor_comp_ι :
    fgModuleEquivalence.{u}.functor ⋙ (ConjLinearSpace.isFG (-1)).ι =
      (ModuleCat.isFG ℍ).ι ⋙ restrictHamilton := by
  rw [← moduleEquivalence_functor]
  -- The inclusion after the lift in congrFullSubcategory is the defining composite.
  rfl

/-- Forgetting finiteness after the inverse functor gives the unrestricted inverse,
on objects and on maps. -/
@[simp] theorem fgModuleEquivalence_inverse_comp_ι :
    fgModuleEquivalence.{u}.inverse ⋙ (ModuleCat.isFG ℍ).ι =
      (ConjLinearSpace.isFG (-1)).ι ⋙ moduleEquivalence.inverse := (rfl)

end TauCeti.QuaternionicSpace
