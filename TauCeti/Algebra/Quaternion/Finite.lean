/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ModuleEquivalence.Basic
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Finite Hamilton modules and quaternionic spaces

For a left Hamilton module, `ModuleCat.finite_restrictHamilton_iff`
identifies finite dimension after complex restriction with finite generation
over the Hamilton quaternions. Thus `TauCeti.QuaternionicSpace.fgModuleEquivalence`
restricts the correspondence on both objects and morphisms to finite dimensions.
Its defining equality `fgModuleEquivalence_def` identifies the inherited unit and counit.
The theorem `TauCeti.QuaternionicSpace.finrank_space` compares the dimensions: the complex
dimension is twice the dimension over the Hamilton quaternions.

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

/-- The complex dimension of a quaternionic space is twice the dimension of its Hamilton
module. For infinite-dimensional spaces both sides are zero. -/
-- Not a `simp` lemma: it would rewrite each complex dimension of a quaternionic space.
theorem finrank_space (X : QuaternionicSpace.{u}) :
    Module.finrank ℂ X.space = 2 * Module.finrank ℍ X.toHamiltonModule := by
  let := Module.restrictScalars ℝ ℂ X.space
  have := IsScalarTower.restrictScalars ℝ ℂ X.space
  let := Module.restrictScalars ℝ ℍ X.toHamiltonModule
  have := IsScalarTower.restrictScalars ℝ ℍ X.toHamiltonModule
  let e : X.space ≃ₗ[ℝ] X.toHamiltonModule :=
    X.toHamilton.toLinearEquiv fun r x ↦ by
      rw [← algebraMap_smul ℍ r (X.toHamilton x), smul_toHamilton, ← algebraMap_smul ℂ r x]
      congr 1
      have h : (⟨(algebraMap ℝ ℍ r).imJ, (algebraMap ℝ ℍ r).imK⟩ : ℂ) = 0 :=
        Complex.ext (by simp) (by simp)
      have h' : (⟨(algebraMap ℝ ℍ r).re, (algebraMap ℝ ℍ r).imI⟩ : ℂ) = algebraMap ℝ ℂ r :=
        Complex.ext (by simp) (by simp)
      rw [h, h', zero_smul, add_zero]
  have h := finrank_real_eq_two_mul_finrank_complex (V := X.space)
  rw [e.finrank_eq, ← Module.finrank_mul_finrank ℝ ℍ X.toHamiltonModule,
    Quaternion.finrank_eq_four] at h
  omega

end TauCeti.QuaternionicSpace
