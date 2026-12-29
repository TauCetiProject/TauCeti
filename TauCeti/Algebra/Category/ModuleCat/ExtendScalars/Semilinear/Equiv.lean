/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Linearization of semilinear equivalences

Along a ring isomorphism `e : R ≃+* S`, evaluation on `1 ⊗ m` identifies isomorphisms
out of the scalar extension of `M` with `e`-semilinear equivalences out of `M`.
This restricts `ModuleCat.extendScalarsHomEquivSemilinearMap` to invertible maps.
The reason is that restriction of scalars along `e` is an equivalence, so the unit
`m ↦ 1 ⊗ m` of the extension-restriction adjunction is already bijective.
-/

public section

open CategoryTheory
open scoped ChangeOfRings

universe u v w

namespace ModuleCat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (e : R ≃+* S)
  {M : ModuleCat.{max w v} R} {N : ModuleCat.{max w v} S}

/-- For a change of scalars along a ring isomorphism, the linearization of a semilinear
map is an isomorphism exactly when the semilinear map is bijective. -/
theorem isIso_extendScalarsHomEquivSemilinearMap_symm_iff (g : M →ₛₗ[(e : R →+* S)] N) :
    IsIso ((extendScalarsHomEquivSemilinearMap e M N).symm g) ↔
      Function.Bijective g := by
  let L := (extendScalarsHomEquivSemilinearMap e M N).symm g
  let : (restrictScalars.{max w v} (e : R →+* S)).IsEquivalence :=
    restrictScalars_isEquivalence_of_ringEquiv e
  let η := (extendRestrictScalarsAdj (e : R →+* S)).unit.app M
  have h (m : M) : L (η m) = g m := by
    simp only [η, extendRestrictScalarsAdj_unit_app_apply]
    exact extendScalarsHomEquivSemilinearMap_symm_apply_one_tmul (e : R →+* S)
      (M := M) (N := N) g m
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (Function.Bijective.of_comp_iff L (ConcreteCategory.bijective_of_isIso η)).symm.trans
    (iff_of_eq (congrArg Function.Bijective (funext h)))

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- A semilinear equivalence along a ring isomorphism has invertible linearization. -/
instance isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap (g : M ≃ₛₗ[(e : R →+* S)] N) :
    IsIso ((extendScalarsHomEquivSemilinearMap e M N).symm g.toLinearMap) :=
  (isIso_extendScalarsHomEquivSemilinearMap_symm_iff e _).mpr g.bijective

variable (M N)

/-- Isomorphisms from the extension of scalars along `e` correspond to `e`-semilinear
equivalences on the original modules. -/
noncomputable def extendScalarsIsoEquivSemilinearEquiv :
    ((extendScalars (e : R →+* S)).obj M ≅ N) ≃ (M ≃ₛₗ[(e : R →+* S)] N) where
  toFun i := LinearEquiv.ofBijective (extendScalarsHomEquivSemilinearMap e M N i.hom)
    ((isIso_extendScalarsHomEquivSemilinearMap_symm_iff e _).mp (by
      rw [Equiv.symm_apply_apply]
      infer_instance))
  invFun g := by
    haveI := isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap e g
    exact asIso ((extendScalarsHomEquivSemilinearMap e M N).symm g.toLinearMap)
  left_inv i := Iso.ext ((extendScalarsHomEquivSemilinearMap e M N).symm_apply_apply _)
  right_inv g := by
    apply LinearEquiv.toLinearMap_injective
    exact (extendScalarsHomEquivSemilinearMap e M N).apply_symm_apply g.toLinearMap

variable {M N}

/-- The operator associated to a linearization is its value on `1 ⊗ m`. -/
@[simp] theorem extendScalarsIsoEquivSemilinearEquiv_apply
    (i : (extendScalars (e : R →+* S)).obj M ≅ N) (m : M) :
    extendScalarsIsoEquivSemilinearEquiv e M N i m = i.hom ((1 : S) ⊗ₜ[R,(e : R →+* S)] m) :=
  extendScalarsHomEquivSemilinearMap_apply _ _ _

/-- Linearizing a semilinear equivalence sends `s ⊗ m` to `s • g m`. -/
@[simp] theorem extendScalarsIsoEquivSemilinearEquiv_symm_hom_tmul
    (g : M ≃ₛₗ[(e : R →+* S)] N) (s : S) (m : M) :
    ((extendScalarsIsoEquivSemilinearEquiv e M N).symm g).hom (s ⊗ₜ[R,(e : R →+* S)] m) =
      s • g m :=
  extendScalarsHomEquivSemilinearMap_symm_apply_tmul _ _ _ _

/-- The inverse linearization sends `n` to `1 ⊗ g⁻¹(n)`. -/
@[simp] theorem extendScalarsIsoEquivSemilinearEquiv_symm_inv_apply
    (g : M ≃ₛₗ[(e : R →+* S)] N) (n : N) :
    ((extendScalarsIsoEquivSemilinearEquiv e M N).symm g).inv n =
      (1 : S) ⊗ₜ[R,(e : R →+* S)] g.symm n := by
  apply ((extendScalarsIsoEquivSemilinearEquiv e M N).symm g).toLinearEquiv.symm_apply_eq.mpr
  exact ((extendScalarsIsoEquivSemilinearEquiv_symm_hom_tmul e g 1 _).trans
    (by simp)).symm

/-- Along a ring isomorphism the unit of scalar extension is a semilinear equivalence. -/
noncomputable def extendScalarsSemilinearEquivOfRingEquiv (P : ModuleCat.{max w v} R) :
    P ≃ₛₗ[(e : R →+* S)] (extendScalars (e : R →+* S)).obj P :=
  extendScalarsIsoEquivSemilinearEquiv e P _ (Iso.refl _)

@[simp] theorem extendScalarsSemilinearEquivOfRingEquiv_apply (P : ModuleCat.{max w v} R) (m : P) :
    extendScalarsSemilinearEquivOfRingEquiv e P m = (1 : S) ⊗ₜ[R,(e : R →+* S)] m := by
  rw [extendScalarsSemilinearEquivOfRingEquiv, extendScalarsIsoEquivSemilinearEquiv_apply,
    Iso.refl_hom]
  exact ModuleCat.id_apply _ _

/-- The inverse sends a pure tensor to the vector scaled by the inverse image of its scalar. -/
@[simp] theorem extendScalarsSemilinearEquivOfRingEquiv_symm_tmul
    (P : ModuleCat.{max w v} R) (s : S) (m : P) :
    (extendScalarsSemilinearEquivOfRingEquiv e P).symm (s ⊗ₜ[R,(e : R →+* S)] m) =
      e.symm s • m := by
  apply (extendScalarsSemilinearEquivOfRingEquiv e P).symm_apply_eq.mpr
  rw [map_smulₛₗ, RingHom.coe_coe, RingEquiv.apply_symm_apply,
    extendScalarsSemilinearEquivOfRingEquiv_apply]
  exact (ExtendScalars.smul_one_tmul (e : R →+* S) s m).symm

end ModuleCat
