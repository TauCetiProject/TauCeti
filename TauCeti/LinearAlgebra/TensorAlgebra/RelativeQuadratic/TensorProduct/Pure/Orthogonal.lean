/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Orthogonal
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Pure.Blocks
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Pure.Pairing
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Pure blocks of the right orthogonal

In a pure block the other coefficient algebra acts as a scalar extension.
Projectivity of that algebra over the ground ring makes its linear functionals
detect the extended relation space. Evaluating at coefficients equal to one
then suffices by right linearity. Combining the two tests with the mixed
crossing identifies the preimage of the entire orthogonal.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 30 (Git tree
`6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

open MulOpposite
open scoped TensorProduct TauCeti.BimoduleRightDual TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct BimoduleRightDual

variable {k A B V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]

attribute [local instance 100] BalancedTensorProduct.leftModule BalancedTensorProduct.rightModule
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightIsScalarTower
  BalancedTensorProduct.outerSMulCommClass Algebra.TensorProduct.External.rightAction
  Algebra.TensorProduct.External.rightTower

local notation "C" => A ⊗[k] B
local notation "G" => GeneratorModule k A B V W
local notation "Vd" => BimoduleRightDual A V
local notation "Wd" => BimoduleRightDual B W
local notation "Gd" => GeneratorModule k A B Vd Wd
local notation "Ud" => BalancedTensorProduct k C Gd Gd
local notation "F" => fourBlocks k A B V W
local notation "Fd" => fourBlocks k A B Vd Wd
local notation "ds" => dualSquareMap k A B V W
local notation "pair" => tensorMap k C G G

/-- Vanishing on the pure left relations is membership in the extended left orthogonal. -/
theorem mem_leftRelationBlock_orthogonal_iff [Module.Projective k B]
    (R : Relations k A V) (z : Ud) :
    (Fd z).1.1 ∈ leftRelationBlock (B := B) (orthogonal R) ↔
      ∀ x ∈ leftRelationBlock (B := B) R, pair (ds z) ((F).symm ((x, 0), (0, 0))) = 0 := by
  rw [mem_leftRelationBlock_iff_tensorComponent]
  constructor
  · intro hz x hx
    obtain ⟨t, rfl⟩ := (mem_leftRelationBlock_iff_range R x).1 hx
    clear hx
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      simpa only [← map_add, Prod.mk_add_mk, add_zero] using congrArg₂ (· + ·) hu hv
    | tmul r b =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
      have h : (F).symm (((r.val ⊗ₜ[k] b), 0), (0, 0)) =
          op ((1 : A) ⊗ₜ[k] b) • (F).symm ((r.val ⊗ₜ[k] (1 : B), 0), (0, 0)) := by
        apply (F).injective
        simp [smul_eq_mul_unop]
      rw [h, map_smul]
      apply smul_eq_zero_of_right
      apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
      intro f
      rw [tensorComponent_tensorMap_dualSquareMap_left, map_zero]
      have hr := (Subbimodule.mem_restrictScalars_toSubmodule k).1 r.property
      simpa only [tensorBimoduleMap_apply] using (mem_orthogonal_iff _ _).1 (hz f) r.val hr
  · intro hz f
    apply (mem_orthogonal_iff _ _).2
    intro r hr
    rw [tensorBimoduleMap_apply, ← tensorComponent_tensorMap_dualSquareMap_left,
      hz _ (tmul_one_mem_leftRelationBlock R hr), map_zero]

/-- Vanishing on the pure right relations is membership in the extended right orthogonal. -/
theorem mem_rightRelationBlock_orthogonal_iff [Module.Projective k A]
    (P : Relations k B W) (z : Ud) :
    (Fd z).2.2 ∈ rightRelationBlock (A := A) (orthogonal P) ↔
      ∀ x ∈ rightRelationBlock (A := A) P, pair (ds z) ((F).symm ((0, 0), (0, x))) = 0 := by
  rw [mem_rightRelationBlock_iff_tensorComponent]
  constructor
  · intro hz x hx
    obtain ⟨t, rfl⟩ := (mem_rightRelationBlock_iff_range P x).1 hx
    clear hx
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      simpa only [← map_add, Prod.mk_add_mk, add_zero] using congrArg₂ (· + ·) hu hv
    | tmul a r =>
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
      have h : (F).symm ((0, 0), (0, a ⊗ₜ[k] r.val)) =
          op (a ⊗ₜ[k] (1 : B)) • (F).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] r.val)) := by
        apply (F).injective
        simp [smul_eq_mul_unop]
      rw [h, map_smul]
      apply smul_eq_zero_of_right
      apply (TensorProduct.comm k A B).injective
      apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
      intro f
      rw [tensorComponent_tensorMap_dualSquareMap_right, map_zero, map_zero]
      have hr := (Subbimodule.mem_restrictScalars_toSubmodule k).1 r.property
      simpa only [tensorBimoduleMap_apply] using (mem_orthogonal_iff _ _).1 (hz f) r.val hr
  · intro hz f
    apply (mem_orthogonal_iff _ _).2
    intro r hr
    rw [tensorBimoduleMap_apply, ← tensorComponent_tensorMap_dualSquareMap_right,
      hz _ (one_tmul_mem_rightRelationBlock P hr), map_zero, map_zero]

/-- Pulling the orthogonal of the product relations back along the dual generator map
gives the product of the orthogonals with crossing parameter `-q`. Injectivity of the
external pairing suffices, even when the generator comparison is not invertible. -/
theorem dualSquareMap_mem_orthogonal_iff [Module.Projective k A] [Module.Projective k B]
    (R : Relations k A V) (P : Relations k B W) (q : k)
    (hinj : Function.Injective (BimoduleRightDual.external k A B V W)) (z : Ud) :
    ds z ∈ orthogonal (productRelations R P q) ↔
      z ∈ productRelations (orthogonal R) (orthogonal P) (-q) := by
  rw [mem_orthogonal_productRelations_iff R P q hinj, mem_productRelations_iff,
    mem_leftRelationBlock_orthogonal_iff, mem_rightRelationBlock_orthogonal_iff,
    ← neg_smul (-q) (Fd z).2.1, neg_neg]

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
