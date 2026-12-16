/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.External

/-!
# Right dual of the generating bimodule of a tensor product

The dual generators of the two factors act on product generators by the external
pairing. The regular coefficients act by left multiplication. This map respects both
actions, so it induces a map of balanced squares. When `V` and `W` are finitely generated
projective as right modules over `A` and `B`, respectively, both maps are equivalences.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stages 23 and 26 (final Git tree
`6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.BimoduleRightDual

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BimoduleRightDual

section Generators

variable (k A B V W : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommMonoid V] [Module k V] [Module Aᵐᵒᵖ V] [IsScalarTower k Aᵐᵒᵖ V]
  [AddCommMonoid W] [Module k W] [Module Bᵐᵒᵖ W] [IsScalarTower k Bᵐᵒᵖ W]

local notation "C" => A ⊗[k] B
local notation "F" => BimoduleRightDual A V
local notation "J" => BimoduleRightDual B W
local notation "G" => GeneratorModule k A B V W
local notation "Gd" => GeneratorModule k A B F J
local notation "mkG" => GeneratorModule.mk k A B V W
local notation "mkD" => GeneratorModule.mk k A B F J

attribute [local instance 100] Algebra.TensorProduct.External.rightAction

private def generatorDualSource : Gd ≃ₗ[k]
    (F ⊗[k] BimoduleRightDual B B) × (BimoduleRightDual A A ⊗[k] J) :=
  (generatorEquiv k A B F J).trans <|
    (TensorProduct.congr (LinearEquiv.refl k F)
      (AlgEquiv.moduleEndSelfOp k (A := B)).toLinearEquiv).prodCongr
    (TensorProduct.congr (AlgEquiv.moduleEndSelfOp k (A := A)).toLinearEquiv
      (LinearEquiv.refl k J))

private def generatorDualTarget :
    (BimoduleRightDual C (V ⊗[k] B) × BimoduleRightDual C (A ⊗[k] W)) ≃ₗ[k]
      BimoduleRightDual C G :=
  let coordinates : G ≃ₗ[Cᵐᵒᵖ] (V ⊗[k] B) × (A ⊗[k] W) :=
    { __ := (generatorEquiv k A B V W).toAddEquiv
      map_smul' := generatorEquiv_op_smul k A B V W }
  (LinearMap.coprodEquiv k).trans (LinearEquiv.congrLeft C k coordinates.symm)

/-- The product of the two dual generator families maps to the right dual of the
product generators, using the external pairing on each summand. -/
def generatorDualMap : Gd →ₗ[k] BimoduleRightDual C G :=
  (generatorDualTarget k A B V W).toLinearMap ∘ₗ
    (external k A B V B).prodMap (external k A B A W) ∘ₗ
    (generatorDualSource k A B V W).toLinearMap

local notation "e" => generatorDualMap k A B V W

private theorem coe_generatorDualMap :
    ⇑e = generatorDualTarget k A B V W ∘
      Prod.map (external k A B V B) (external k A B A W) ∘ generatorDualSource k A B V W := by
  simp only [generatorDualMap, LinearMap.coe_comp, LinearMap.coe_prodMap,
    LinearEquiv.coe_toLinearMap]

/-- Evaluation on elementary coordinates keeps the order of the coefficients in both bases. -/
@[simp] theorem generatorDualMap_apply (f : F) (g : J) (a c : A) (b d : B) (v : V) (w : W) :
    e (mkD (f ⊗ₜ[k] b) (a ⊗ₜ[k] g)) (mkG (v ⊗ₜ[k] d) (c ⊗ₜ[k] w)) =
      (f v ⊗ₜ[k] (b * d)) + ((a * c) ⊗ₜ[k] g w) := by
  simp [coe_generatorDualMap, generatorDualSource, generatorDualTarget]

/-- A functional on the product generators reads only its first summand on a left input. -/
@[simp] theorem generatorDualMap_apply_left (f : F) (g : J) (a : A) (b d : B) (v : V) :
    e (mkD (f ⊗ₜ[k] b) (a ⊗ₜ[k] g)) (mkG (v ⊗ₜ[k] d) 0) = f v ⊗ₜ[k] (b * d) := by
  simpa using generatorDualMap_apply k A B V W f g a 0 b d v 0

/-- A functional on the product generators reads only its second summand on a right input. -/
@[simp] theorem generatorDualMap_apply_right (f : F) (g : J) (a c : A) (b : B) (w : W) :
    e (mkD (f ⊗ₜ[k] b) (a ⊗ₜ[k] g)) (mkG 0 (c ⊗ₜ[k] w)) = (a * c) ⊗ₜ[k] g w := by
  simpa using generatorDualMap_apply k A B V W f g a c b 0 0 w

/-- A functional supported on the first summand ignores the second input coordinate. -/
@[simp] theorem generatorDualMap_left_apply (f : F) (b : B) (v : V) (d : B) (c : A) (w : W) :
    e (mkD (f ⊗ₜ[k] b) 0) (mkG (v ⊗ₜ[k] d) (c ⊗ₜ[k] w)) = f v ⊗ₜ[k] (b * d) := by
  simpa using generatorDualMap_apply k A B V W f 0 0 c b d v w

/-- A functional supported on the second summand ignores the first input coordinate. -/
@[simp] theorem generatorDualMap_right_apply (a : A) (g : J) (v : V) (d : B) (c : A) (w : W) :
    e (mkD 0 (a ⊗ₜ[k] g)) (mkG (v ⊗ₜ[k] d) (c ⊗ₜ[k] w)) = (a * c) ⊗ₜ[k] g w := by
  simpa using generatorDualMap_apply k A B V W 0 g a c 0 d v w

/-- Left scalars multiply values in the product base. -/
@[simp] theorem generatorDualMap_smul (c : C) (z : Gd) : e (c • z) = c • e z := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply, smul_eq_mul]
  induction c using TensorProduct.inductionOn with
  | add c d hc hd => simp only [add_smul, map_add, LinearMap.add_apply, add_mul, hc, hd]
  | tmul a b =>
    induction z using GeneratorModule.inductionOn_tmul with
    | ha x y hx hy => simp only [smul_add, map_add, LinearMap.add_apply, mul_add, hx, hy]
    | ht f d c g =>
      induction x using GeneratorModule.inductionOn_tmul with
      | ha x y hx hy => simp only [map_add, mul_add, hx, hy]
      | ht v t s w =>
        simp [_root_.Algebra.TensorProduct.tmul_mul_tmul, LinearMap.smul_apply, mul_add, mul_assoc]

section FiniteProjective

variable [Module.Projective Aᵐᵒᵖ V] [Module.Finite Aᵐᵒᵖ V]
  [Module.Projective Bᵐᵒᵖ W] [Module.Finite Bᵐᵒᵖ W]

/-- For `V` and `W` finitely generated projective as right modules over `A` and `B`,
respectively, the product of the dual generators identifies with the right dual of
the product generators. -/
def generatorDualEquiv : Gd ≃ₗ[k] BimoduleRightDual C G := by
  refine LinearEquiv.ofBijective e ?_
  let : Module.Finite Aᵐᵒᵖ A := .equiv (opLinearEquiv Aᵐᵒᵖ).symm
  let : Module.Free Aᵐᵒᵖ A := .of_equiv (opLinearEquiv Aᵐᵒᵖ).symm
  let : Module.Finite Bᵐᵒᵖ B := .equiv (opLinearEquiv Bᵐᵒᵖ).symm
  let : Module.Free Bᵐᵒᵖ B := .of_equiv (opLinearEquiv Bᵐᵒᵖ).symm
  rw [coe_generatorDualMap]
  exact (LinearEquiv.bijective _).comp
    (((external_bijective k A B V B).prodMap (external_bijective k A B A W)).comp
      (LinearEquiv.bijective _))

/-- The generator equivalence has the external pairing as its forward map. -/
@[simp] theorem generatorDualEquiv_apply (z : Gd) :
    generatorDualEquiv k A B V W z = e z := (rfl)

/-- The underlying linear map of the generator equivalence is the generator pairing. -/
@[simp] theorem generatorDualEquiv_toLinearMap :
    (generatorDualEquiv k A B V W).toLinearMap = e :=
  LinearMap.ext (generatorDualEquiv_apply k A B V W)

end FiniteProjective

variable [Module A V] [IsScalarTower k A V] [SMulCommClass A Aᵐᵒᵖ V]
  [Module B W] [IsScalarTower k B W] [SMulCommClass B Bᵐᵒᵖ W]

/-- Right scalars act on functionals by precomposition with the left action. -/
@[simp] theorem generatorDualMap_op_smul (c : C) (z : Gd) : e (op c • z) = op c • e z := by
  apply LinearMap.ext
  intro x
  rw [OppositeDual.rightDualModule_smul_apply]
  induction c using TensorProduct.inductionOn with
  | add c d hc hd => simp only [op_add, add_smul, map_add, LinearMap.add_apply, hc, hd]
  | tmul a b =>
    induction z using GeneratorModule.inductionOn_tmul with
    | ha x y hx hy => simp only [smul_add, map_add, LinearMap.add_apply, hx, hy]
    | ht f d c g =>
      induction x using GeneratorModule.inductionOn_tmul with
      | ha x y hx hy => simp only [smul_add, map_add, hx, hy]
      | ht v t s w => simp [mul_assoc]

end Generators

section Square

variable (k A B V W : Type*) [CommRing k] [Ring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommMonoid V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommMonoid W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]

local notation "C" => A ⊗[k] B
local notation "G" => GeneratorModule k A B V W
local notation "Gd" => GeneratorModule k A B (BimoduleRightDual A V) (BimoduleRightDual B W)
local notation "e" => generatorDualMap k A B V W
local notation "tm" => BalancedTensorProduct.tmul k C

/-- Apply the generator pairing in both positions of the balanced square. -/
def dualSquareMap : BalancedTensorProduct k C Gd Gd →ₗ[k]
    BalancedTensorProduct k C (BimoduleRightDual C G) (BimoduleRightDual C G) :=
  BalancedTensorProduct.map e e (generatorDualMap_op_smul k A B V W)
    (generatorDualMap_smul k A B V W)

/-- On a pure tensor the two generator pairings act separately. -/
@[simp] theorem dualSquareMap_tmul (x y : Gd) :
    dualSquareMap k A B V W (tm x y) = tm (e x) (e y) := by
  rw [dualSquareMap, BalancedTensorProduct.map_tmul]

variable [Module.Projective Aᵐᵒᵖ V] [Module.Finite Aᵐᵒᵖ V]
  [Module.Projective Bᵐᵒᵖ W] [Module.Finite Bᵐᵒᵖ W]

local notation "E" => generatorDualEquiv k A B V W

/-- When both generators are finite projective on the right, the generator equivalence
identifies the two balanced squares. -/
def dualSquareEquiv : BalancedTensorProduct k C Gd Gd ≃ₗ[k]
    BalancedTensorProduct k C (BimoduleRightDual C G) (BimoduleRightDual C G) :=
  BalancedTensorProduct.congr E E
    (fun a z ↦ by simp only [generatorDualEquiv_apply, generatorDualMap_op_smul])
    (fun a z ↦ by simp only [generatorDualEquiv_apply, generatorDualMap_smul])

/-- The square equivalence extends the balanced square map on arbitrary tensors. -/
@[simp] theorem dualSquareEquiv_apply (z : BalancedTensorProduct k C Gd Gd) :
    dualSquareEquiv k A B V W z = dualSquareMap k A B V W z := by
  simp only [dualSquareEquiv, BalancedTensorProduct.congr_apply, generatorDualEquiv_toLinearMap,
    dualSquareMap]

end Square

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
