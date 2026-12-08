/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.GroundExtension.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Scalar extension of the relative tensor square

Extending the two inputs of a relative tensor square from `k` to `K` and balancing over
`K ⊗[k] S` gives the scalar extension of the original square over `S`. The comparison
descends the distributivity of scalar extension over ordinary tensor products.

The unit map on the square is adapted from the unpublished DGAInfinity §11.1 formalisation by
The Tau Ceti contributors, stage 16 (Git tree `48934a6c2c08c688bf40cd4f61901666ab87a326`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti.RelativeGroundExtension

universe uk uK uS uV

variable (k : Type uk) (K : Type uK) (S : Type uS) (V : Type uV)
  [CommRing k] [CommRing K] [Algebra k K] [Semiring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V]

attribute [local instance low] CentralBaseChange.module

local notation "B" => K ⊗[k] S
local notation "M" => K ⊗[k] V
local notation "T" => BalancedTensorProduct k S V V
local notation "U" => BalancedTensorProduct K B M M

/-- View the extended square as a ground module for the unit-extension map. -/
local instance : Module k U := Module.restrictScalars k K U
/-- Restricting scalars gives the compatible ground and extended scalar actions. -/
local instance : IsScalarTower k K U := IsScalarTower.restrictScalars k K U

/-- Extend both factors of a balanced tensor by inserting the unit of the new ground ring. -/
def extendSquare : T →ₗ[k] U := by
  let i := TensorProduct.mk k K V 1
  let f := ((BalancedTensorProduct.mk K B : M →ₗ[K] M →ₗ[K] U).restrictScalars₁₂ k k).compl₁₂ i i
  refine BalancedTensorProduct.lift f ?_
  intro s v w
  simpa only [f, i, LinearMap.compl₁₂_apply, LinearMap.restrictScalars₁₂_apply_apply,
    BalancedTensorProduct.mk_apply, TensorProduct.mk_apply, op_tmul_smul_tmul,
    CentralBaseChange.tmul_smul_tmul, one_mul] using
      BalancedTensorProduct.balance K B ((1 : K) ⊗ₜ[k] s) ((1 : K) ⊗ₜ[k] v) ((1 : K) ⊗ₜ[k] w)

/-- Extending a pure balanced tensor inserts the unit scalar in each factor. -/
@[simp]
theorem extendSquare_tmul (v w : V) :
    extendSquare k K S V (BalancedTensorProduct.tmul k S v w) =
      BalancedTensorProduct.tmul K B ((1 : K) ⊗ₜ[k] v) ((1 : K) ⊗ₜ[k] w) := by
  simp only [extendSquare, BalancedTensorProduct.lift_tmul, LinearMap.compl₁₂_apply,
    LinearMap.restrictScalars₁₂_apply_apply, BalancedTensorProduct.mk_apply, TensorProduct.mk_apply]

private def squareTensorMap : M ⊗[K] M →ₗ[K] K ⊗[k] T :=
  (BalancedTensorProduct.mkQ k S).baseChange K ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange k K V V).symm.toLinearMap

omit [Algebra k S] [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] in
private theorem squareTensorMap_tmul (a b : K) (v w : V) :
    squareTensorMap k K S V ((a ⊗ₜ[k] v) ⊗ₜ[K] (b ⊗ₜ[k] w)) =
      (a * b) ⊗ₜ[k] BalancedTensorProduct.tmul k S v w := by
  simp only [squareTensorMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    BalancedTensorProduct.mkQ_tmul]

private theorem squareTensorMap_balanced (s : B) (x y : M) :
    squareTensorMap k K S V ((op s • x) ⊗ₜ[K] y) = squareTensorMap k K S V (x ⊗ₜ[K] (s • y)) := by
  induction s using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [op_add, add_smul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hs, ht]
  | tmul c s =>
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [smul_add, TensorProduct.add_tmul, map_add, hx, hx']
    | tmul a v =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [smul_add, TensorProduct.tmul_add, map_add, hy, hy']
      | tmul b w =>
        rw [op_tmul_smul_tmul, CentralBaseChange.tmul_smul_tmul, squareTensorMap_tmul,
          squareTensorMap_tmul, BalancedTensorProduct.balance, mul_assoc c a b, mul_left_comm c a b]

private def squareMap : U →ₗ[K] K ⊗[k] T :=
  BalancedTensorProduct.lift ((TensorProduct.mk K M M).compr₂ (squareTensorMap k K S V))
    (fun s x y ↦ by
      simpa only [LinearMap.compr₂_apply, TensorProduct.mk_apply] using
        squareTensorMap_balanced k K S V s x y)

private theorem squareMap_tmul (a b : K) (v w : V) :
    squareMap k K S V (BalancedTensorProduct.tmul K B (a ⊗ₜ[k] v) (b ⊗ₜ[k] w)) =
      (a * b) ⊗ₜ[k] BalancedTensorProduct.tmul k S v w := by
  rw [squareMap, BalancedTensorProduct.lift_tmul, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    squareTensorMap_tmul]

private theorem liftBaseChange_extendSquare_tmul (c : K) (v w : V) :
    (extendSquare k K S V).liftBaseChange K (c ⊗ₜ[k] BalancedTensorProduct.tmul k S v w) =
      BalancedTensorProduct.tmul K B (c ⊗ₜ[k] v) ((1 : K) ⊗ₜ[k] w) := by
  rw [LinearMap.liftBaseChange_tmul, extendSquare_tmul, ← BalancedTensorProduct.smul_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem squareMap_rightInverse :
    (squareMap k K S V).comp ((extendSquare k K S V).liftBaseChange K) = LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro c z
  induction z using BalancedTensorProduct.induction_on with
  | ht v w =>
    rw [LinearMap.comp_apply, liftBaseChange_extendSquare_tmul, squareMap_tmul, mul_one,
      LinearMap.id_apply]
  | ha z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']

private theorem squareMap_leftInverse :
    ((extendSquare k K S V).liftBaseChange K).comp (squareMap k K S V) = LinearMap.id := by
  apply BalancedTensorProduct.hom_ext
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [BalancedTensorProduct.add_tmul, map_add, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [BalancedTensorProduct.tmul_add, map_add, hy, hy']
    | tmul b w =>
      rw [LinearMap.comp_apply, squareMap_tmul, liftBaseChange_extendSquare_tmul,
        LinearMap.id_apply]
      conv_rhs => rw [TensorProduct.tmul_eq_smul_one_tmul b w]
      rw [BalancedTensorProduct.tmul_smul, ← BalancedTensorProduct.smul_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_comm b a]

/-- The balanced square over the extended base is the scalar extension of the original square. -/
def squareEquiv : U ≃ₗ[K] K ⊗[k] T :=
  LinearEquiv.ofLinearMap (squareMap k K S V) ((extendSquare k K S V).liftBaseChange K)
    (squareMap_rightInverse k K S V) (squareMap_leftInverse k K S V)

/-- The comparison multiplies the two extended scalar coefficients on pure tensors. -/
@[simp]
theorem squareEquiv_tmul (a b : K) (v w : V) :
    squareEquiv k K S V (BalancedTensorProduct.tmul K B (a ⊗ₜ[k] v) (b ⊗ₜ[k] w)) =
      (a * b) ⊗ₜ[k] BalancedTensorProduct.tmul k S v w :=
  squareMap_tmul k K S V a b v w

/-- The inverse inserts the unit scalar in the second factor of a pure balanced tensor. -/
@[simp]
theorem squareEquiv_symm_tmul (c : K) (v w : V) :
    (squareEquiv k K S V).symm (c ⊗ₜ[k] BalancedTensorProduct.tmul k S v w) =
      BalancedTensorProduct.tmul K B (c ⊗ₜ[k] v) ((1 : K) ⊗ₜ[k] w) :=
  liftBaseChange_extendSquare_tmul k K S V c v w

/-- The unit map on the square corresponds to tensoring with the unit scalar. -/
@[simp]
theorem squareEquiv_symm_one_tmul (z : T) :
    (squareEquiv k K S V).symm ((1 : K) ⊗ₜ[k] z) = extendSquare k K S V z :=
  LinearMap.liftBaseChange_one_tmul K (extendSquare k K S V) z

end TauCeti.RelativeGroundExtension
