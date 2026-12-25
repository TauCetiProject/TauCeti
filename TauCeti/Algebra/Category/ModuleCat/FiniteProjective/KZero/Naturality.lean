/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CommRing
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map

/-!
# Naturality of the left and right module descriptions of projective K₀

For commutative rings the identification `TauCeti.KZero.splitK0Equiv` commutes with extension
of scalars. This lets one compute the right-module map `TauCeti.KZero.map` using a left-module
trivialization, for instance when complexifying the sections of a real vector bundle.

The identification from left to right modules is itself extension along `RingEquiv.toOpposite`.
The square formed by a ring homomorphism and its opposite therefore compares two composite
extensions, to which `RingHom.finiteProjectiveModulesExtendScalarsCompIso` applies.
-/

public section

open CategoryTheory

namespace TauCeti.KZero

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Viewing left modules as right modules on projective K₀ amounts to extending scalars
along the canonical isomorphism from a commutative ring to its opposite. -/
theorem splitK0Equiv_symm_toAddMonoidHom (R : Type u) [CommRing R] :
    (splitK0Equiv R).symm.toAddMonoidHom =
      SplitK0.map.{u, u}
        (RingEquiv.toOpposite R).toRingHom.finiteProjectiveModulesExtendScalars := by
  refine SplitK0.hom_ext fun P ↦ ?_
  rw [AddEquiv.coe_toAddMonoidHom, splitK0Equiv_symm_of, SplitK0.map_of]
  let e := RingEquiv.toOpposite R
  refine (SplitK0.of_extendScalars_obj ?_).symm
  exact (BalancedExtension.equivOfSemilinearEquiv
    (e.symm.restrictScalarsSemilinearEquiv P.obj).symm).trans
      (eqToIso (finiteProjectiveRightEquivalence_functor_obj_obj R P)).symm.toLinearEquiv

/-- Converting a left-module class to a right-module class commutes with scalar extension. -/
@[simp]
theorem map_splitK0Equiv_symm {f : R →+* S}
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    map f ((splitK0Equiv R).symm x) =
      (splitK0Equiv S).symm (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x) := by
  have h : (map f).comp (splitK0Equiv R).symm.toAddMonoidHom =
      (splitK0Equiv S).symm.toAddMonoidHom.comp
        (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars) := by
    rw [map_eq_splitK0Map, splitK0Equiv_symm_toAddMonoidHom,
      splitK0Equiv_symm_toAddMonoidHom, ← SplitK0.map_comp, ← SplitK0.map_comp]
    exact SplitK0.map_congr fun P ↦ ⟨(RingHom.finiteProjectiveModulesExtendScalarsCompIso
      (RingEquiv.toOpposite R).toRingHom (RingHom.op f) f (RingEquiv.toOpposite S).toRingHom
      (RingHom.ext fun _ ↦ rfl)).app P⟩
  exact DFunLike.congr_fun h x

/-- The left-module description of the image under `KZero.map` is extension along the
original ring map. -/
@[simp]
theorem splitK0Equiv_map {f : R →+* S} (x : KZero R) :
    splitK0Equiv S (map f x) =
      SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars (splitK0Equiv R x) := by
  rw [← AddEquiv.eq_symm_apply, ← map_splitK0Equiv_symm, AddEquiv.symm_apply_apply]

end TauCeti.KZero
