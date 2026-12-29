/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Semilinear.Equiv
public import TauCeti.Algebra.Ring.Subring.EqLocus
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Scalar extension of difference cohomology

An intertwining ring isomorphism preserves and reflects injectivity and surjectivity
of `frobeniusSubOne`. The induced isomorphism of fixed rings gives semilinear equivalences
on the kernel and cokernel, with evaluation formulas on vectors and quotient classes.
For a flat module, injectivity descends along a faithful scalar action.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f) (M : FrobeniusModuleCat σ)

/-- The map into the scalar extension intertwines the difference operator. -/
theorem extendScalars_frobeniusSubOne_one_tmul (m : M.carrier) :
    ((extendScalars f h).obj M).frobeniusSubOne ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] M.frobeniusSubOne m := by
  let _ := f.toAlgebra
  -- Match the tensor product with the algebra structure induced by f.
  erw [frobeniusSubOne_apply, frobeniusSubOne_apply, extendScalars_frobenius_one_tmul]
  exact (TensorProduct.tmul_sub (R := R) (1 : S) (M.frobenius m) m).symm

/-- For a flat module `N` over `R` and a faithful `R`-algebra `S`, injectivity of
`frobeniusSubOne` on the scalar extension implies injectivity on `N`. -/
theorem frobeniusSubOne_injective_of_extendScalars [Algebra R S] [FaithfulSMul R S]
    (he : (algebraMap R S).comp σ = τ.comp (algebraMap R S))
    (N : FrobeniusModuleCat σ) [Module.Flat R N.carrier]
    (hi : Function.Injective ((extendScalars (algebraMap R S) he).obj N).frobeniusSubOne) :
    Function.Injective N.frobeniusSubOne := by
  intro x y hxy
  apply ModuleCat.ExtendScalars.oneTmul_injective (S := S) N.carrier
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  apply hi
  exact (extendScalars_frobeniusSubOne_one_tmul _ he N x).trans <|
    (congrArg (fun m ↦ (1 : S) ⊗ₜ[R,algebraMap R S] m) hxy).trans
      (extendScalars_frobeniusSubOne_one_tmul _ he N y).symm

end BaseChange

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (e : R ≃+* S) (h : (e : R →+* S).comp σ = τ.comp (e : R →+* S)) (M : FrobeniusModuleCat σ)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- A ring isomorphism intertwining the Frobenius maps induces a semilinear equivalence of the
original and scalar-extended module carriers over the induced isomorphism of fixed rings. -/
def carrierEquivOfRingEquiv :
    M.carrier ≃ₛₗ[(
      (e : R →+* S).eqLocusIdEquivOfRangeSubset e.injective h.symm (fun y _ ↦ e.surjective y) :
      σ.eqLocus (RingHom.id R) →+* τ.eqLocus (RingHom.id S))]
      ((extendScalars (e : R →+* S) h).obj M).carrier where
  toAddEquiv := (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier).toAddEquiv
  map_smul' r m := by
    -- The additive equivalence forgets the ambient scalar rings. Unfold both fixed-ring
    -- actions to apply semilinearity over R and S before restricting the scalars.
    change ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier (r.val • m) =
      ((e : R →+* S).eqLocusIdEquivOfRangeSubset e.injective h.symm
        (fun y _ ↦ e.surjective y) r).val •
        ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier m
    erw [RingHom.coe_eqLocusIdEquivOfRangeSubset_apply, map_smulₛₗ]

@[simp] theorem carrierEquivOfRingEquiv_apply (m : M.carrier) :
    carrierEquivOfRingEquiv e h M m =
      ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier m := (rfl)

@[simp] theorem carrierEquivOfRingEquiv_symm_apply
    (v : ((extendScalars (e : R →+* S) h).obj M).carrier) :
    (carrierEquivOfRingEquiv e h M).symm v =
      (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier).symm v := (rfl)

/-- `extendScalarsSemilinearEquivOfRingEquiv` intertwines `frobeniusSubOne`. -/
theorem extendScalarsSemilinearEquivOfRingEquiv_frobeniusSubOne (m : M.carrier) :
    ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier (M.frobeniusSubOne m) =
      ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne
        (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier m) := by
  rw [ModuleCat.extendScalarsSemilinearEquivOfRingEquiv_apply,
    ModuleCat.extendScalarsSemilinearEquivOfRingEquiv_apply]
  exact (extendScalars_frobeniusSubOne_one_tmul _ h M m).symm

/-- Transport the fixed vectors along an intertwining change of rings. -/
def kerEquivOfRingEquiv :
    LinearMap.ker M.frobeniusSubOne ≃ₛₗ[(
      (e : R →+* S).eqLocusIdEquivOfRangeSubset e.injective h.symm (fun y _ ↦ e.surjective y) :
      σ.eqLocus (RingHom.id R) →+* τ.eqLocus (RingHom.id S))]
      LinearMap.ker ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne :=
  (carrierEquivOfRingEquiv e h M).ofSubmodules _ _
    (let E := carrierEquivOfRingEquiv e h M
     E.map_ker_of_intertwine E _ _ fun x ↦
       (extendScalarsSemilinearEquivOfRingEquiv_frobeniusSubOne e h M x).symm)

@[simp] theorem kerEquivOfRingEquiv_apply_val (x : LinearMap.ker M.frobeniusSubOne) :
    (kerEquivOfRingEquiv e h M x).val =
      ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier x.val := by
  rw [kerEquivOfRingEquiv, LinearEquiv.ofSubmodules_apply, carrierEquivOfRingEquiv_apply]

@[simp] theorem kerEquivOfRingEquiv_symm_apply_val
    (x : LinearMap.ker ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne) :
    ((kerEquivOfRingEquiv e h M).symm x).val =
      (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier).symm x.val := by
  rw [kerEquivOfRingEquiv, LinearEquiv.ofSubmodules_symm_apply,
    carrierEquivOfRingEquiv_symm_apply]

/-- Transport the quotient by the image of Frobenius minus the identity. -/
def cokerEquivOfRingEquiv :
    (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) ≃ₛₗ[(
      (e : R →+* S).eqLocusIdEquivOfRangeSubset e.injective h.symm (fun y _ ↦ e.surjective y) :
      σ.eqLocus (RingHom.id R) →+* τ.eqLocus (RingHom.id S))]
      (((extendScalars (e : R →+* S) h).obj M).carrier ⧸
        LinearMap.range ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne) :=
  Submodule.Quotient.equiv _ _ (carrierEquivOfRingEquiv e h M)
    (let E := carrierEquivOfRingEquiv e h M
     E.map_range_of_intertwine E _ _ fun x ↦
       (extendScalarsSemilinearEquivOfRingEquiv_frobeniusSubOne e h M x).symm)

@[simp] theorem cokerEquivOfRingEquiv_mk (x : M.carrier) :
    cokerEquivOfRingEquiv e h M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier x) := by
  rw [cokerEquivOfRingEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, carrierEquivOfRingEquiv_apply]
  -- Both quotient classes use the same submodule of the fixed-ring carrier.
  rfl

@[simp] theorem cokerEquivOfRingEquiv_symm_mk
    (x : ((extendScalars (e : R →+* S) h).obj M).carrier) :
    (cokerEquivOfRingEquiv e h M).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ((ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier).symm x) := by
  rw [cokerEquivOfRingEquiv, Submodule.Quotient.equiv_symm, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, carrierEquivOfRingEquiv_symm_apply]

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects injectivity of
`frobeniusSubOne`. -/
theorem extendScalars_frobeniusSubOne_injective_iff_of_ringEquiv :
    Function.Injective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Injective M.frobeniusSubOne := by
  refine (EquivLike.injective_comp
    (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier)
    ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne).symm.trans ?_
  refine (iff_of_eq (congrArg Function.Injective
    (funext (extendScalarsSemilinearEquivOfRingEquiv_frobeniusSubOne e h M)).symm)).trans ?_
  exact EquivLike.comp_injective _ _

/-- Scalar extension along an intertwining ring isomorphism preserves and reflects surjectivity of
`frobeniusSubOne`. -/
theorem extendScalars_frobeniusSubOne_surjective_iff_of_ringEquiv :
    Function.Surjective ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne ↔
      Function.Surjective M.frobeniusSubOne := by
  refine (EquivLike.surjective_comp
    (ModuleCat.extendScalarsSemilinearEquivOfRingEquiv e M.carrier)
    ((extendScalars (e : R →+* S) h).obj M).frobeniusSubOne).symm.trans ?_
  refine (iff_of_eq (congrArg Function.Surjective
    (funext (extendScalarsSemilinearEquivOfRingEquiv_frobeniusSubOne e h M)).symm)).trans ?_
  exact EquivLike.comp_surjective _ _

end RingEquiv

end TauCeti.FrobeniusModuleCat
