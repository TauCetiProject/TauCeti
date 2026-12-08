/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.LeftDual
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.DoubleOrthogonal
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Congr

/-!
# Left quadratic duals and the mixed double quadratic quotient

The left-dual presentation is defined on left-linear forms themselves. On an evaluated
mixed bidual tensor, the left pairing equals the original right pairing in reversed order.
Consequently evaluation on generators identifies the original presentation with the actual
left quadratic dual of its right quadratic dual when the relation quotient is separated.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 06 (`06-direct-left-quadratic-dual.patch`,
Git tree `d66d6bb4e5d6d32f0975552067654e80128a4989`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

open scoped BimoduleLeftDual BimoduleRightDual

universe v uS uV

variable (k : Type v) (S : Type uS) (V : Type uV) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "L" => Module.Dual S
local notation "T" => BalancedTensorProduct k S V V

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass

namespace RelativeQuadraticAlgebra

variable {k S V} (R : Relations k S V)

/-- Left quadratic relations, defined in the balanced square of the actual left dual. -/
def leftDualRelations : Relations k S (L V) where
  carrier := {z | ∀ x ∈ R, BimoduleLeftDual.tensorBimoduleMap k S V V z x = 0}
  zero_mem' x _ := by rw [map_zero, LinearMap.zero_apply]
  add_mem' hz hw x hx := by rw [map_add, LinearMap.add_apply, hz x hx, hw x hx, zero_add]
  smul_mem' c z hz x hx := by
    induction c using TensorProduct.inductionOn with
    | tmul s b =>
      have h : op s • x ∈ R := by
        simpa only [mem_rightRelations_iff] using
          (rightRelations R).smul_mem (op s) ((mem_rightRelations_iff R x).2 hx)
      rw [← op_unop b, BimoduleLeftDual.tensorBimoduleMap_smul_tmul_apply, hz _ h, zero_mul]
    | add a b ha hb => rw [add_smul, map_add, LinearMap.add_apply, ha, hb, zero_add]

/-- Membership means that the ordered left pairing vanishes on the original relations. -/
theorem mem_leftDualRelations_iff (z : BalancedTensorProduct k S (L V) (L V)) :
    z ∈ leftDualRelations R ↔ ∀ x ∈ R, BimoduleLeftDual.tensorBimoduleMap k S V V z x = 0 := Iff.rfl

/-- The relative quadratic quotient presented on left-linear dual generators. -/
abbrev leftQuadraticDual := RelativeQuadraticAlgebra (leftDualRelations R)

open BimoduleRightDual

variable [Module.Finite Sᵐᵒᵖ V] [Module.Projective Sᵐᵒᵖ V]
local notation "e" => LinearEquiv.restrictScalars k (unopDualEvalEquiv S V)
local notation "QDual" => BimoduleRightDual S (T ⧸ rightRelations R)

/-- Mixed evaluation pulls the left-dual relation space back to the left annihilator. -/
theorem mixedTensor_mem_leftDualRelations_iff (p : T) :
    mixedBidualTensorEquiv k S V V p ∈ leftDualRelations (orthogonal R) ↔
      p ∈ leftOrthogonal k S V (orthogonal R) := by
  simp only [mem_leftDualRelations_iff, mem_leftOrthogonal_iff, leftPair_mixed]

/-- The quadratic algebra and the left quadratic dual of its right dual are isomorphic
under the base, by evaluation on their explicit generator bimodules. -/
def mixedQuadraticDualEquiv (hsep : (LinearMap.id : QDual →ₗ[S] QDual).SeparatingRight) :
    RelativeQuadraticAlgebra R ≃ₐ[k] leftQuadraticDual (orthogonal R) := by
  have hs : Function.Surjective (tensorBimoduleMap k S V V) := by
    rw [← tensorBimoduleEquiv_toLinearMap]
    exact (tensorBimoduleEquiv k S V V).surjective
  have hl (s : S) (v : V) : e (s • v) = s • e v :=
    unopDualEvalEquiv_smul_left S V s v
  have hr (s : S) (v : V) : e (op s • v) = op s • e v :=
    (unopDualEvalEquiv S V).map_smul (op s) v
  refine congrBase R _ (AlgEquiv.refl : S ≃ₐ[k] S) e hl hr fun p ↦ ?_
  change BalancedTensorProduct.congrBase (RingEquiv.refl S) e e hr hl p ∈ _ ↔ _
  rw [BalancedTensorProduct.congrBase_refl]
  rw [← mixedBidualTensorEquiv_apply]
  exact (mixedTensor_mem_leftDualRelations_iff R p).trans (by
    rw [leftOrthogonal_orthogonal_of_separates R hs hsep])

/-- The mixed comparison is an isomorphism under the specified base algebra. -/
@[simp]
theorem mixedQuadraticDualEquiv_base
    (hsep : (LinearMap.id : QDual →ₗ[S] QDual).SeparatingRight) (s : S) :
    mixedQuadraticDualEquiv R hsep (base R s) = base (leftDualRelations (orthogonal R)) s := by
  unfold mixedQuadraticDualEquiv
  apply congrBase_base

/-- The mixed comparison sends a generator to its evaluation on right-linear forms. -/
@[simp]
theorem mixedQuadraticDualEquiv_ι
    (hsep : (LinearMap.id : QDual →ₗ[S] QDual).SeparatingRight) (v : V) :
    mixedQuadraticDualEquiv R hsep (ι R v) =
      ι (leftDualRelations (orthogonal R)) (unopDualEvalEquiv S V v) := by
  unfold mixedQuadraticDualEquiv
  apply congrBase_ι

end RelativeQuadraticAlgebra

end TauCeti
