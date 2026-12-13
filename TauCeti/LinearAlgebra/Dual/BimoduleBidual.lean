/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual
import TauCeti.Algebra.TensorProduct.Module

/-!
# Evaluation in the mixed bimodule bidual

The left dual of a bimodule consists of left-linear functionals. Its left action
precomposes with the right action on the input, and its right action multiplies values.
Open the scope `TauCeti.BimoduleLeftDual` to use the left action on the arguments.

Evaluation in the left dual of the right dual is a bimodule equivalence for finite
projective right modules.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 05 (`05-mixed-double-orthogonality.patch`,
Git tree `7ccad13929f67629b4b46b1d4aab9584addd5a91`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

namespace BimoduleLeftDual

variable (S : Type*) (M : Type*) [Semiring S] [AddCommMonoid M] [Module S M]
  [Module Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ M]

/-- The left action on the dual acts on arguments through the right action on the bimodule. -/
@[instance_reducible]
def leftModule : Module S (Module.Dual S M) := by
  letI : Module Sᵐᵒᵖᵐᵒᵖ (Module.Dual S M) :=
    inferInstanceAs (Module (DomMulAct Sᵐᵒᵖ) (M →ₗ[S] S))
  exact Module.compHom _ (RingEquiv.opOp S).toRingHom

/-- Precomposition as a scalar action, also when a commutative base allows a separate
codomain action on the same space of linear maps. -/
abbrev leftSMul : SMul S (Module.Dual S M) := (leftModule S M).toDistribMulAction.toSMul

attribute [local instance] leftModule

/-- Left scalar multiplication of a functional precomposes by the right action. -/
@[simp]
theorem smul_apply (s : S) (f : Module.Dual S M) (m : M) :
    (s • f) m = f (op s • m) := (rfl)

/-- The left action on arguments commutes with the right action on values. -/
theorem smulCommClass : SMulCommClass S Sᵐᵒᵖ (Module.Dual S M) := ⟨fun _ _ _ ↦ rfl⟩

variable (k : Type*) [CommSemiring k] [Algebra k S] [SMul k M] [IsScalarTower k S M]
  [IsScalarTower k Sᵐᵒᵖ M]

/-- The left action induces the ground-semiring action on functionals. -/
theorem leftIsScalarTower : IsScalarTower k S (Module.Dual S M) :=
  IsScalarTower.of_algebraMap_smul fun r f ↦ LinearMap.ext fun m ↦ by
    rw [smul_apply, ← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul Sᵐᵒᵖ,
      LinearMap.smul_apply, ← IsScalarTower.algebraMap_smul S r m, map_smul,
      IsScalarTower.algebraMap_smul S]

attribute [scoped instance 1100] leftModule leftSMul
attribute [scoped instance] smulCommClass leftIsScalarTower

end BimoduleLeftDual

namespace BimoduleRightDual

section Bidual

variable (S : Type*) (M : Type*) [Semiring S] [AddCommMonoid M] [Module Sᵐᵒᵖ M] [Module S M]
  [SMulCommClass S Sᵐᵒᵖ M] [Module.Finite Sᵐᵒᵖ M] [Module.Projective Sᵐᵒᵖ M]

local notation "D" => BimoduleRightDual S M
local notation "LD" => Module.Dual S D

attribute [local instance] BimoduleRightDual.rightModule BimoduleRightDual.smulCommClass
  BimoduleRightDual.rightIsScalarTower BimoduleLeftDual.leftModule BimoduleLeftDual.smulCommClass
  BimoduleLeftDual.leftIsScalarTower

/-- Evaluation in the mixed bidual intertwines the left actions. -/
theorem unopDualEvalEquiv_smul_left (s : S) (m : M) :
    unopDualEvalEquiv S M (s • m) = s • unopDualEvalEquiv S M m := by
  ext f
  rw [BimoduleLeftDual.smul_apply, unopDualEvalEquiv_apply, unopDualEvalEquiv_apply,
    BimoduleRightDual.op_smul_apply]

variable (k : Type*) [CommSemiring k] [Algebra k S] [Module k M]
  [IsScalarTower k S M] [IsScalarTower k Sᵐᵒᵖ M]

local notation "E" => S ⊗[k] Sᵐᵒᵖ

/-- The original bimodule as an enveloping-algebra module. -/
local instance : Module E M := TensorProduct.Algebra.module
/-- The enveloping action on the left dual of the right dual. -/
local instance : Module E LD := TensorProduct.Algebra.module

/-- Finite projective right-module bidual evaluation as a bimodule equivalence. -/
def mixedBidualEquiv : M ≃ₗ[E] LD := by
  let e := unopDualEvalEquiv S M
  let F : M →ₗ[E] LD := Algebra.TensorProduct.linearMapOfFactors M
    (e.restrictScalars k).toLinearMap
    (fun s m ↦ by
      simpa only [TensorProduct.Algebra.smul_def, one_smul, LinearEquiv.coe_toLinearMap,
        LinearEquiv.restrictScalars_apply] using unopDualEvalEquiv_smul_left S M s m)
    (fun b m ↦ by
      simpa only [TensorProduct.Algebra.smul_def, one_smul, LinearEquiv.coe_toLinearMap,
        LinearEquiv.restrictScalars_apply] using e.map_smul b m)
  have hF (m : M) : F m = e m :=
    Algebra.TensorProduct.linearMapOfFactors_apply ..
  exact
    { __ := F
      invFun := e.symm
      left_inv := fun m ↦ by rw [LinearMap.toFun_eq_coe, hF, LinearEquiv.symm_apply_apply]
      right_inv := fun f ↦ by rw [LinearMap.toFun_eq_coe, hF, LinearEquiv.apply_symm_apply] }

/-- Mixed bidual evaluation applies a functional to the vector. -/
@[simp]
theorem mixedBidualEquiv_apply (m : M) (f : D) : mixedBidualEquiv S M k m f = f m := by
  simpa only [mixedBidualEquiv, LinearEquiv.coe_mk, Algebra.TensorProduct.linearMapOfFactors_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply] using
    unopDualEvalEquiv_apply S M m f

/-- In a right dual basis, inverse mixed evaluation has coefficients given by the
left-linear functional on the basis forms. -/
theorem mixedBidualEquiv_symm_eq_sum {ι : Type*} [Fintype ι] (v : ι → M) (f : ι → D)
    (hb : ∀ m : M, ∑ i, op (f i m) • v i = m) (u : LD) :
    (mixedBidualEquiv S M k).symm u = ∑ i, op (u (f i)) • v i := by
  rw [← hb ((mixedBidualEquiv S M k).symm u)]
  apply Finset.sum_congr rfl
  intro i _
  have h := LinearMap.congr_fun ((mixedBidualEquiv S M k).apply_symm_apply u) (f i)
  rw [mixedBidualEquiv_apply] at h
  rw [h]

end Bidual

end BimoduleRightDual

end TauCeti
