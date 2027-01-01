/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.Algebra.Quaternion.ModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.RingTheory.SimpleModule.EndOpposite

/-!
# Simple quaternionic spaces

The simple objects in the category of complex spaces with a conjugate-linear operator of
square minus one are the spaces of complex dimension two, and they are all isomorphic.

## Main results

* `TauCeti.QuaternionicSpace.finrank_space`: the complex dimension of a quaternionic space is
  twice the dimension of its Hamilton module.
* `TauCeti.QuaternionicSpace.simple_iff_isSimpleModule`: a quaternionic space is simple exactly
  when its Hamilton module is simple.
* `TauCeti.QuaternionicSpace.simple_iff_finrank_eq_two`: a quaternionic space is simple exactly
  when its complex dimension is two.
* `TauCeti.QuaternionicSpace.nonempty_iso_of_simple`: two simple quaternionic spaces are
  isomorphic.

The functor `TauCeti.restrictHamilton` from Hamilton modules to quaternionic spaces is additive.
It sends the Hamilton quaternions with left multiplication to a simple quaternionic space.

## References

* `TauCeti.restrictHamilton` is the equivalence that transfers simplicity from Hamilton modules.
* Mathlib's `simple_iff_isSimpleModule'` identifies simple objects and simple modules.
-/

public section

open CategoryTheory Quaternion

universe u

namespace TauCeti

/-- Restriction to complex scalars preserves sums of morphisms. -/
instance : restrictHamilton.{u}.Additive where
  map_add {M N f g} := by
    have h (k : M ⟶ N) (y : M) := ModuleCat.Hom.restrictHamilton_map_apply k y
    have e (y : M) : (f + g) y = f y + g y := by simp
    -- `restrictScalars` unfolds here: the vectors of `N` and their sums are those of its
    -- restriction to `ℂ`. No rewrite applies, because the two sides have different carriers.
    have s (a b : N) : eqToHom N.restrictHamilton_space.symm (a + b) =
        eqToHom N.restrictHamilton_space.symm a + eqToHom N.restrictHamilton_space.symm b :=
      map_add (eqToHom N.restrictHamilton_space.symm).hom a b
    have key (y : M) : ConjLinearSpace.hom (restrictHamilton.map (f + g))
        (eqToHom M.restrictHamilton_space.symm y) =
          ConjLinearSpace.hom (restrictHamilton.map f) (eqToHom M.restrictHamilton_space.symm y) +
          ConjLinearSpace.hom (restrictHamilton.map g)
            (eqToHom M.restrictHamilton_space.symm y) := by
      rw [h, e, s, h, h]
    refine ConjLinearSpace.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    obtain ⟨y, rfl⟩ := (eqToIso M.restrictHamilton_space.symm).toLinearEquiv.surjective x
    rw [ConjLinearSpace.hom_add, ModuleCat.hom_add, LinearMap.add_apply, Iso.toLinearEquiv_apply,
      eqToIso.hom]
    -- `restrictScalars` unfolds again: `y` is a vector of the restriction of `M`.
    exact key y

namespace QuaternionicSpace

variable (X : QuaternionicSpace.{u})

-- The three characterizations below are not `simp` lemmas. `finrank_space` would rewrite the
-- dimension in `simple_iff_finrank_eq_two`, and the two criteria for `Simple X` have the same
-- left side, so the caller chooses between the Hamilton module and the complex dimension.
/-- The complex dimension of a quaternionic space is twice the dimension of its Hamilton
module. For infinite-dimensional spaces both sides are zero. -/
theorem finrank_space :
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

/-- A quaternionic space is simple exactly when its Hamilton module is simple. -/
theorem simple_iff_isSimpleModule : Simple X ↔ IsSimpleModule ℍ X.toHamiltonModule := by
  rw [← simple_iff_isSimpleModule', ← Simple.iff_of_iso X.restrictHamiltonIso]
  exact CategoryTheory.simple_obj_iff restrictHamilton X.toHamiltonModule

/-- The Hamilton quaternions with left multiplication form a simple quaternionic space. -/
instance : Simple (restrictHamilton.obj (ModuleCat.of ℍ ℍ)) :=
  CategoryTheory.simple_obj restrictHamilton (ModuleCat.of ℍ ℍ)

/-- A quaternionic space is simple exactly when its complex dimension is two. -/
theorem simple_iff_finrank_eq_two : Simple X ↔ Module.finrank ℂ X.space = 2 := by
  rw [simple_iff_isSimpleModule, isSimpleModule_iff_finrank_eq_one, finrank_space]
  omega

/-- Any two simple quaternionic spaces are isomorphic. -/
theorem nonempty_iso_of_simple (Y : QuaternionicSpace.{u}) [Simple X] [Simple Y] :
    Nonempty (X ≅ Y) := by
  have := X.simple_iff_isSimpleModule.mp ‹_›
  have := Y.simple_iff_isSimpleModule.mp ‹_›
  have := IsSimpleModule.nontrivial ℍ X.toHamiltonModule
  have := IsSimpleModule.nontrivial ℍ Y.toHamiltonModule
  obtain ⟨v, hv⟩ := exists_ne (0 : X.toHamiltonModule)
  obtain ⟨w, hw⟩ := exists_ne (0 : Y.toHamiltonModule)
  exact ⟨X.restrictHamiltonIso.symm ≪≫ restrictHamilton.mapIso
    ((IsSimpleModule.smulEquiv ℍ hv).symm.trans (IsSimpleModule.smulEquiv ℍ hw)).toModuleIso ≪≫
      Y.restrictHamiltonIso⟩

end QuaternionicSpace

end TauCeti
