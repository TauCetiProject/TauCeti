/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Relations

/-!
# Ordered words in the product presentation

The four block inclusions recover the four ordered words on the two generator
families. In the presented quadratic algebra the reverse mixed word is the
crossing parameter times the forward word.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct RelativeQuadraticAlgebra

section GeneratorMaps

variable (k A B V W : Type*) [CommSemiring k]
  [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

local notation "X" => V ⊗[k] B
local notation "Y" => A ⊗[k] W
local notation "G" => GeneratorModule k A B V W

section Left

variable [One B]

/-- Generators from the left algebra. -/
def leftGenerator : V →ₗ[k] G :=
  (generatorEquiv k A B V W).symm.toLinearMap.comp
    ((LinearMap.inl k X Y).comp ((TensorProduct.mk k V B).flip 1))

/-- A left generator has right base factor one and zero right coordinate. -/
theorem leftGenerator_apply (v : V) :
    leftGenerator k A B V W v = GeneratorModule.mk k A B V W (v ⊗ₜ[k] (1 : B)) 0 := by
  apply (generatorEquiv k A B V W).injective
  simp [leftGenerator]

end Left

section Right

variable [One A]

/-- Generators from the right algebra. -/
def rightGenerator : W →ₗ[k] G :=
  (generatorEquiv k A B V W).symm.toLinearMap.comp
    ((LinearMap.inr k X Y).comp (TensorProduct.mk k A W 1))

/-- A right generator has left base factor one and zero left coordinate. -/
theorem rightGenerator_apply (w : W) :
    rightGenerator k A B V W w = GeneratorModule.mk k A B V W 0 ((1 : A) ⊗ₜ[k] w) := by
  apply (generatorEquiv k A B V W).injective
  simp [rightGenerator]

end Right

end GeneratorMaps

section GeneratorActions

variable {k A B V W : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

local notation "l" => leftGenerator k A B V W
local notation "r" => rightGenerator k A B V W
local notation "iA" => (_root_.Algebra.TensorProduct.includeLeft : A →ₐ[k] (A ⊗[k] B))
local notation "iB" => (_root_.Algebra.TensorProduct.includeRight : B →ₐ[k] (A ⊗[k] B))

section Left

variable [Module A V] [IsScalarTower k A V] [Module B W] [IsScalarTower k B W]

/-- The left generator map intertwines the left action with the left base inclusion. -/
theorem leftGenerator_smul (s : A) (v : V) : l (s • v) = iA s • l v := by
  apply (generatorEquiv k A B V W).injective
  simp [leftGenerator_apply, _root_.Algebra.TensorProduct.includeLeft_apply]

/-- The right generator map intertwines the left action with the right base inclusion. -/
theorem rightGenerator_smul (s : B) (v : W) : r (s • v) = iB s • r v := by
  apply (generatorEquiv k A B V W).injective
  simp [rightGenerator_apply, _root_.Algebra.TensorProduct.includeRight_apply]

/-- The left action of the right base on a left generator fills its right tensor factor. -/
@[simp] theorem one_tmul_smul_leftGenerator (b : B) (v : V) :
    ((1 : A) ⊗ₜ[k] b) • l v = GeneratorModule.mk k A B V W (v ⊗ₜ[k] b) 0 := by
  apply (generatorEquiv k A B V W).injective
  simp [leftGenerator_apply]

/-- The left action of the left base on a right generator fills its left tensor factor. -/
@[simp] theorem tmul_one_smul_rightGenerator (a : A) (w : W) :
    (a ⊗ₜ[k] (1 : B)) • r w = GeneratorModule.mk k A B V W 0 (a ⊗ₜ[k] w) := by
  apply (generatorEquiv k A B V W).injective
  simp [rightGenerator_apply]

end Left

section Right

variable [Module Aᵐᵒᵖ V] [IsScalarTower k Aᵐᵒᵖ V] [Module Bᵐᵒᵖ W] [IsScalarTower k Bᵐᵒᵖ W]

/-- The left generator map intertwines the right action with the left base inclusion. -/
theorem leftGenerator_op_smul (s : A) (v : V) : l (op s • v) = op (iA s) • l v := by
  apply (generatorEquiv k A B V W).injective
  simp [leftGenerator_apply, _root_.Algebra.TensorProduct.includeLeft_apply]

/-- The right generator map intertwines the right action with the right base inclusion. -/
theorem rightGenerator_op_smul (s : B) (v : W) : r (op s • v) = op (iB s) • r v := by
  apply (generatorEquiv k A B V W).injective
  simp [rightGenerator_apply, _root_.Algebra.TensorProduct.includeRight_apply]

/-- The right action of the right base on a left generator fills its right tensor factor. -/
@[simp] theorem op_one_tmul_smul_leftGenerator (b : B) (v : V) :
    op ((1 : A) ⊗ₜ[k] b) • l v = GeneratorModule.mk k A B V W (v ⊗ₜ[k] b) 0 := by
  apply (generatorEquiv k A B V W).injective
  simp [leftGenerator_apply]

/-- The right action of the left base on a right generator fills its left tensor factor. -/
@[simp] theorem op_tmul_one_smul_rightGenerator (a : A) (w : W) :
    op (a ⊗ₜ[k] (1 : B)) • r w = GeneratorModule.mk k A B V W 0 (a ⊗ₜ[k] w) := by
  apply (generatorEquiv k A B V W).injective
  simp [rightGenerator_apply]

end Right

end GeneratorActions

variable (k A B V W : Type*) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W]

local notation "C" => A ⊗[k] B
local notation "D" => fourBlocks k A B V W

local notation "l" => leftGenerator k A B V W
local notation "r" => rightGenerator k A B V W

/-- Two left generators occupy the pure left block. -/
@[simp] theorem fourBlocks_left_left (v v' : V) :
    D (tmul k C (l v) (l v')) = ((tmul k A v v' ⊗ₜ[k] (1 : B), 0), (0, 0)) := by
  simpa [leftGenerator_apply] using
    fourBlocks_tmul k A B V W v v' 0 0 0 0 1 1

/-- A left generator followed by a right generator occupies the forward mixed block. -/
@[simp] theorem fourBlocks_left_right (v : V) (w : W) :
    D (tmul k C (l v) (r w)) = ((0, v ⊗ₜ[k] w), (0, 0)) := by
  simpa [leftGenerator_apply, rightGenerator_apply] using
    fourBlocks_tmul k A B V W v 0 0 w 0 1 1 0

/-- A right generator followed by a left generator occupies the reverse mixed block. -/
@[simp] theorem fourBlocks_right_left (v : V) (w : W) :
    D (tmul k C (r w) (l v)) = ((0, 0), (v ⊗ₜ[k] w, 0)) := by
  simpa [leftGenerator_apply, rightGenerator_apply] using
    fourBlocks_tmul k A B V W 0 v w 0 1 0 0 1

/-- Two right generators occupy the pure right block. -/
@[simp] theorem fourBlocks_right_right (w w' : W) :
    D (tmul k C (r w) (r w')) = ((0, 0), (0, (1 : A) ⊗ₜ[k] tmul k B w w')) := by
  simpa [rightGenerator_apply] using
    fourBlocks_tmul k A B V W 0 0 w w' 1 1 0 0

/-- The inverse pure left block is the ordered word of two left generators. -/
@[simp] theorem fourBlocks_symm_left_left (v v' : V) :
    (D).symm ((tmul k A v v' ⊗ₜ[k] (1 : B), 0), (0, 0)) = tmul k C (l v) (l v') :=
  (D).symm_apply_eq.mpr (fourBlocks_left_left k A B V W v v').symm

/-- The inverse forward mixed block is the left-then-right generator word. -/
@[simp] theorem fourBlocks_symm_left_right (v : V) (w : W) :
    (D).symm ((0, v ⊗ₜ[k] w), (0, 0)) = tmul k C (l v) (r w) :=
  (D).symm_apply_eq.mpr (fourBlocks_left_right k A B V W v w).symm

/-- The inverse reverse mixed block is the right-then-left generator word. -/
@[simp] theorem fourBlocks_symm_right_left (v : V) (w : W) :
    (D).symm ((0, 0), (v ⊗ₜ[k] w, 0)) = tmul k C (r w) (l v) :=
  (D).symm_apply_eq.mpr (fourBlocks_right_left k A B V W v w).symm

/-- The inverse pure right block is the ordered word of two right generators. -/
@[simp] theorem fourBlocks_symm_right_right (w w' : W) :
    (D).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] tmul k B w w')) = tmul k C (r w) (r w') :=
  (D).symm_apply_eq.mpr (fourBlocks_right_right k A B V W w w').symm

variable {k A B V W}

section Evaluation

variable {H H' : Type*} [Ring H] [Algebra k H] [Ring H'] [Algebra k H']

/-- Evaluation on the pure left block is the algebra-map image of the left evaluation
when the maps agree on left generators. -/
theorem eval₂_fourBlocks_symm_left_left
    (j : C →ₐ[k] H) (f : GeneratorModule k A B V W →ₗ[k] H)
    (hl : ∀ (s : C) x, f (s • x) = j s * f x)
    (hr : ∀ (s : C) x, f (op s • x) = f x * j s)
    (j' : A →ₐ[k] H') (f' : V →ₗ[k] H')
    (hl' : ∀ (s : A) x, f' (s • x) = j' s * f' x)
    (hr' : ∀ (s : A) x, f' (op s • x) = f' x * j' s)
    (g : H' →ₐ[k] H) (hf : ∀ v, f (l v) = g (f' v))
    (z : BalancedTensorProduct k A V V) :
    eval₂ j f hl hr ((D).symm ((z ⊗ₜ[k] (1 : B), 0), (0, 0))) =
      g (eval₂ j' f' hl' hr' z) := by
  let leftBlock : BalancedTensorProduct k A V V →ₗ[k] _ :=
    (D).symm.toLinearMap.comp ((LinearMap.inl k _ _).comp ((LinearMap.inl k _ _).comp
      ((TensorProduct.mk k (BalancedTensorProduct k A V V) B).flip 1)))
  have h : (eval₂ j f hl hr).comp leftBlock = g.toLinearMap.comp (eval₂ j' f' hl' hr') :=
    BalancedTensorProduct.hom_ext fun x y ↦ by
      simp only [leftBlock, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
        Prod.zero_eq_mk, LinearMap.flip_apply, TensorProduct.mk_apply, AlgHom.coe_toLinearMap,
        fourBlocks_symm_left_left, eval₂_tmul, hf, map_mul]
  simpa only [leftBlock, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
    Prod.zero_eq_mk, LinearMap.flip_apply, TensorProduct.mk_apply, AlgHom.coe_toLinearMap] using
    LinearMap.congr_fun h z

/-- Evaluation on the pure right block is the algebra-map image of the right evaluation
when the maps agree on right generators. -/
theorem eval₂_fourBlocks_symm_right_right
    (j : C →ₐ[k] H) (f : GeneratorModule k A B V W →ₗ[k] H)
    (hl : ∀ (s : C) x, f (s • x) = j s * f x)
    (hr : ∀ (s : C) x, f (op s • x) = f x * j s)
    (j' : B →ₐ[k] H') (f' : W →ₗ[k] H')
    (hl' : ∀ (s : B) x, f' (s • x) = j' s * f' x)
    (hr' : ∀ (s : B) x, f' (op s • x) = f' x * j' s)
    (g : H' →ₐ[k] H) (hf : ∀ w, f (r w) = g (f' w))
    (z : BalancedTensorProduct k B W W) :
    eval₂ j f hl hr ((D).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] z))) =
      g (eval₂ j' f' hl' hr' z) := by
  let rightBlock : BalancedTensorProduct k B W W →ₗ[k] _ :=
    (D).symm.toLinearMap.comp ((LinearMap.inr k _ _).comp ((LinearMap.inr k _ _).comp
      (TensorProduct.mk k A (BalancedTensorProduct k B W W) 1)))
  have h : (eval₂ j f hl hr).comp rightBlock = g.toLinearMap.comp (eval₂ j' f' hl' hr') :=
    BalancedTensorProduct.hom_ext fun x y ↦ by
      simp only [rightBlock, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inr_apply,
        Prod.zero_eq_mk, TensorProduct.mk_apply, AlgHom.coe_toLinearMap,
        fourBlocks_symm_right_right, eval₂_tmul, hf, map_mul]
  simpa only [rightBlock, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inr_apply,
    Prod.zero_eq_mk, TensorProduct.mk_apply, AlgHom.coe_toLinearMap] using LinearMap.congr_fun h z

end Evaluation

variable [SMulCommClass A Aᵐᵒᵖ V] [SMulCommClass B Bᵐᵒᵖ W]
  (R : Relations k A V) (P : Relations k B W) (q : k)

local notation "Q" => productRelations R P q

/-- The prescribed mixed crossing holds between generator images in the actual quotient. -/
theorem generator_crossing (v : V) (w : W) :
    ι Q (r w) * ι Q (l v) = q • (ι Q (l v) * ι Q (r w)) := by
  let j := base Q
  let f := ι Q
  have h : ∀ z ∈ Q, eval₂ j f (ι_smul Q) (ι_op_smul Q) z = 0 :=
    fun _ hz ↦ eval₂_base_ι_eq_zero Q hz
  have hcross := ((eval₂_productRelations_eq_zero_iff R P q j f (ι_smul Q) (ι_op_smul Q)).1 h).2.2
    (v ⊗ₜ[k] w)
  simp only [fourBlocks_symm_right_left, fourBlocks_symm_left_right] at hcross
  simpa only [eval₂_tmul, f] using hcross

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
