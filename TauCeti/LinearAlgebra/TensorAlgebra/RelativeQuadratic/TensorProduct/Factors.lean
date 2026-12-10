/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Generators
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Braiding

/-!
# Factor maps into a quadratic tensor product presentation

The inclusions of the two quadratic algebras respect the pure relations.
Their generator images satisfy the prescribed crossing in the combined quotient.
This gives the algebra map from the tensor-length product.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct RelativeQuadraticAlgebra

variable {k A B V W : Type*}

local notation "l" => leftGenerator k A B V W
local notation "r" => rightGenerator k A B V W
local notation "iA" => (_root_.Algebra.TensorProduct.includeLeft : A →ₐ[k] (A ⊗[k] B))
local notation "iB" => (_root_.Algebra.TensorProduct.includeRight : B →ₐ[k] (A ⊗[k] B))

variable [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  (R : Relations k A V) (P : Relations k B W) (q : k)

local notation "D" => fourBlocks k A B V W
local notation "Q" => productRelations R P q

/-- The left quadratic quotient maps to the combined presentation. -/
def includeLeftFactor : RelativeQuadraticAlgebra R →ₐ[k] RelativeQuadraticAlgebra Q := by
  let baseMap := (base Q).comp iA
  let genMap := (ι Q).comp l
  have leftAction (a : A) (v : V) : genMap (a • v) = baseMap a * genMap v := by
    simp only [genMap, baseMap, AlgHom.comp_apply, LinearMap.comp_apply, leftGenerator_smul,
      ι_smul]
  have rightAction (a : A) (v : V) : genMap (op a • v) = genMap v * baseMap a := by
    simp only [genMap, baseMap, AlgHom.comp_apply, LinearMap.comp_apply, leftGenerator_op_smul,
      ι_op_smul]
  apply lift R baseMap genMap leftAction rightAction
  intro z hz
  have evalPure (t : BalancedTensorProduct k A V V) :
      eval₂ baseMap genMap leftAction rightAction t =
        eval₂ (base Q) (ι Q) (ι_smul Q) (ι_op_smul Q)
          ((D).symm ((t ⊗ₜ[k] (1 : B), 0), (0, 0))) := by
    induction t using BalancedTensorProduct.induction_on with
    | ht x y =>
      rw [← fourBlocks_left_left k A B V W x y, LinearEquiv.symm_apply_apply]
      simp only [eval₂_tmul, genMap, LinearMap.comp_apply]
    | ha x y hx hy =>
      rw [map_add, hx, hy, ← map_add, ← map_add]
      congr 1
      simp [TensorProduct.add_tmul]
  rw [evalPure z]
  exact eval₂_eq_zero_of_hom Q _ _ _ _ (AlgHom.id k _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (mem_leftRelations R P q hz)

/-- The left factor sends each base element to its image in the product base. -/
@[simp] theorem includeLeftFactor_base (s : A) :
    includeLeftFactor R P q (base R s) = base Q (iA s) := by
  unfold includeLeftFactor
  apply lift_base

/-- The left factor sends each generator to the left summand of the product generators. -/
@[simp] theorem includeLeftFactor_gen (v : V) :
    includeLeftFactor R P q (ι R v) = ι Q (l v) := by
  unfold includeLeftFactor
  apply lift_ι

/-- The right quadratic quotient maps to the combined presentation. -/
def includeRightFactor : RelativeQuadraticAlgebra P →ₐ[k] RelativeQuadraticAlgebra Q := by
  let baseMap := (base Q).comp iB
  let genMap := (ι Q).comp r
  have leftAction (b : B) (w : W) : genMap (b • w) = baseMap b * genMap w := by
    simp only [genMap, baseMap, AlgHom.comp_apply, LinearMap.comp_apply, rightGenerator_smul,
      ι_smul]
  have rightAction (b : B) (w : W) : genMap (op b • w) = genMap w * baseMap b := by
    simp only [genMap, baseMap, AlgHom.comp_apply, LinearMap.comp_apply, rightGenerator_op_smul,
      ι_op_smul]
  apply lift P baseMap genMap leftAction rightAction
  intro z hz
  have evalPure (t : BalancedTensorProduct k B W W) :
      eval₂ baseMap genMap leftAction rightAction t =
        eval₂ (base Q) (ι Q) (ι_smul Q) (ι_op_smul Q)
          ((D).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] t))) := by
    induction t using BalancedTensorProduct.induction_on with
    | ht x y =>
      rw [← fourBlocks_right_right k A B V W x y, LinearEquiv.symm_apply_apply]
      simp only [eval₂_tmul, genMap, LinearMap.comp_apply]
    | ha x y hx hy =>
      rw [map_add, hx, hy, ← map_add, ← map_add]
      congr 1
      simp [TensorProduct.tmul_add]
  rw [evalPure z]
  exact eval₂_eq_zero_of_hom Q _ _ _ _ (AlgHom.id k _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (mem_rightRelations R P q hz)

/-- The right factor sends each base element to its image in the product base. -/
@[simp] theorem includeRightFactor_base (s : B) :
    includeRightFactor R P q (base P s) = base Q (iB s) := by
  unfold includeRightFactor
  apply lift_base

/-- The right factor sends each generator to the right summand of the product generators. -/
@[simp] theorem includeRightFactor_gen (w : W) :
    includeRightFactor R P q (ι P w) = ι Q (r w) := by
  unfold includeRightFactor
  apply lift_ι

/-- The length-braided tensor product maps into the quotient by the pure and mixed relations. -/
def fromLengthProduct : lengthProduct R P q →ₐ[k] RelativeQuadraticAlgebra Q := by
  apply lengthProductLift R P q (includeLeftFactor R P q) (includeRightFactor R P q)
  · intro a b
    simp only [includeRightFactor_base, includeLeftFactor_base, ← map_mul]
    congr 1
    simp [_root_.Algebra.TensorProduct.tmul_mul_tmul]
  · intro a w
    simp only [includeLeftFactor_base, includeRightFactor_gen, ← ι_smul, ← ι_op_smul]
    congr 1
    apply (generatorEquiv k A B V W).injective
    simp [rightGenerator_apply, _root_.Algebra.TensorProduct.includeLeft_apply]
  · intro v b
    simp only [includeRightFactor_base, includeLeftFactor_gen, ← ι_smul, ← ι_op_smul]
    congr 1
    apply (generatorEquiv k A B V W).injective
    simp [leftGenerator_apply, _root_.Algebra.TensorProduct.includeRight_apply]
  · intro v w
    simpa only [includeLeftFactor_gen, includeRightFactor_gen] using generator_crossing R P q v w

/-- An elementary tensor maps to the ordered product of the factor images. -/
@[simp] theorem fromLengthProduct_tmul (x : RelativeQuadraticAlgebra R)
    (y : RelativeQuadraticAlgebra P) :
    fromLengthProduct R P q
      (BraidedTensorProduct.tmul (lengthPiece R) (lengthPiece P) (AddChar.natBichar q) x y) =
      includeLeftFactor R P q x * includeRightFactor R P q y := by
  unfold fromLengthProduct
  apply lengthProductLift_tmul

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
