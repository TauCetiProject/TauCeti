/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.BinaryProduct
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.External

/-!
# The four components of the quadratic generator square of a product

For bases `A` and `B` with generator bimodules `V` and `W`, the product
generators are `(V ⊗ B) × (A ⊗ W)`. Balancing their square over `A ⊗ B`
gives two pure components and two independently labeled mixed components.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BalancedTensorProduct

variable (k A B V W : Type*) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W]

local notation "G" => GeneratorModule k A B V W
local notation "C" => A ⊗[k] B
local notation "X" => V ⊗[k] B
local notation "Y" => A ⊗[k] W
local notation "VX" => BalancedTensorProduct k A V V
local notation "WY" => BalancedTensorProduct k B W W

/-- The `k`-linear equivalence splitting the balanced square of the combined generator bimodule
into the pure left, forward mixed, reverse mixed, and pure right blocks,
in the order `((LL, LR), (RL, RR))`. -/
def fourBlocks : BalancedTensorProduct k C G G ≃ₗ[k]
    ((VX ⊗[k] B) × (V ⊗[k] W)) × ((V ⊗[k] W) × (A ⊗[k] WY)) :=
  (BalancedTensorProduct.congr (generatorEquiv k A B V W) (generatorEquiv k A B V W)
    (fun a ↦ generatorEquiv_op_smul k A B V W (op a)) (generatorEquiv_smul k A B V W)).trans <|
  (prodLeft k C X Y (X × Y)).trans <|
    ((prodRight k C X X Y).prodCongr (prodRight k C Y X Y)).trans <|
      (((External.interchange k A B V B V B).trans
          (TensorProduct.congr (LinearEquiv.refl k VX) (lid k B B))).prodCongr
        (External.mixedForward k A B V W)).prodCongr
      ((External.mixedReverse k A B W V).prodCongr
        ((External.interchange k A B A W A W).trans
          (TensorProduct.congr (lid k A A) (LinearEquiv.refl k WY))))

/-- The two mixed coordinates absorb the base factors according to their word order. -/
@[simp] theorem fourBlocks_tmul (v v' : V) (w w' : W) (a a' : A) (b b' : B) :
    fourBlocks k A B V W (tmul k C (GeneratorModule.mk k A B V W (v ⊗ₜ[k] b) (a ⊗ₜ[k] w))
      (GeneratorModule.mk k A B V W (v' ⊗ₜ[k] b') (a' ⊗ₜ[k] w'))) =
      ((tmul k A v v' ⊗ₜ[k] (b * b'), (op a' • v) ⊗ₜ[k] (b • w')),
        ((a • v') ⊗ₜ[k] (op b' • w), (a * a') ⊗ₜ[k] tmul k B w w')) := by
  simp [fourBlocks]

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
