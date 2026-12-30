/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.Algebra.Quaternion.ModuleEquivalence

/-!
# Finite Hamilton modules and quaternionic spaces

For any real square parameter, `TauCeti.ConjLinearSpace.isFG` selects the objects with
finite-dimensional underlying complex space. For square minus one,
`ModuleCat.finite_restrictHamilton_iff` identifies this condition with finite generation
over the Hamilton quaternions. Thus `TauCeti.QuaternionicSpace.fgModuleEquivalence`
restricts the correspondence on both objects and morphisms to finite dimensions.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §10.5, for the real place.
* `TauCeti.QuaternionicSpace.moduleEquivalence` for the unrestricted correspondence.
-/

public noncomputable section

open CategoryTheory Quaternion TauCeti

universe u

namespace TauCeti.ConjLinearSpace

/-- Objects whose underlying complex vector space is finite-dimensional. -/
def isFG (c : ℝ) : ObjectProperty (ConjLinearSpace.{u} c) :=
  fun X ↦ Module.Finite ℂ X.space

variable {c : ℝ}

/-- The finite generation condition concerns only the underlying vector space. -/
@[simp] theorem isFG_iff (X : ConjLinearSpace c) :
    isFG c X ↔ Module.Finite ℂ X.space := Iff.rfl

/-- Isomorphisms preserve finite dimension for every fixed square parameter. -/
instance (c : ℝ) : (isFG.{u} c).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    have := (isFG_iff X).mp h
    apply (isFG_iff Y).mpr
    apply Module.Finite.of_surjective (hom e.hom).hom
    intro y
    refine ⟨hom e.inv y, ?_⟩
    exact ConcreteCategory.congr_hom (by rw [← hom_comp, e.inv_hom_id, hom_id] :
      hom e.inv ≫ hom e.hom = 𝟙 Y.space) y

end TauCeti.ConjLinearSpace

/-- Scalar restriction from the Hamilton quaternions to the complex numbers
preserves and reflects finite generation. -/
@[simp] theorem ModuleCat.finite_restrictHamilton_iff (M : ModuleCat ℍ) :
    Module.Finite ℂ M.restrictHamiltonObj.space ↔ Module.Finite ℍ M := by
  rw [M.restrictHamiltonObj_space]
  let := Module.compHom M ofComplex.toRingHom
  let := Module.restrictScalars ℝ ℍ M
  let := IsScalarTower.restrictScalars ℝ ℍ M
  let := ofComplex.isScalarTower_compHom (M := M)
  -- Restriction uses compHom on the same carrier. No equality of bundled spaces
  -- rewrites the module instance in the finiteness predicate.
  change Module.Finite ℂ M ↔ Module.Finite ℍ M
  constructor
  · intro h
    have : Module.Finite ℝ M := Module.Finite.trans ℂ M
    exact Module.Finite.of_restrictScalars_finite ℝ ℍ M
  · intro h
    have : Module.Finite ℝ M := Module.Finite.trans ℍ M
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ M

namespace TauCeti.QuaternionicSpace

/-- Finite left Hamilton modules correspond to finite-dimensional complex spaces
with a conjugate-linear square root of minus the identity. -/
def fgModuleEquivalence :
    FGModuleCat.{u} ℍ ≌ (ConjLinearSpace.isFG.{u} (-1)).FullSubcategory :=
  moduleEquivalence.congrFullSubcategory (by
    funext M
    apply propext
    rw [ObjectProperty.prop_inverseImage_iff, moduleEquivalence_functor,
      ModuleCat.restrictHamilton_obj, ConjLinearSpace.isFG_iff, ModuleCat.isFG_iff]
    exact M.finite_restrictHamilton_iff)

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
