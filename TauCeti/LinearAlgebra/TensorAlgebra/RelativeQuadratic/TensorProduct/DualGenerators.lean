/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Induction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.External

/-!
# Right dual of the generating bimodule of a tensor product

The generators of the product of the dual presentations identify with the right dual of
the original product generators. On each summand, the regular module contributes left
multiplication by the corresponding coefficient. Both actions of the tensor product
algebra are preserved, so the comparison induces an equivalence of balanced squares.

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
  [Module.Projective Aᵐᵒᵖ V] [Module.Finite Aᵐᵒᵖ V]
  [Module.Projective Bᵐᵒᵖ W] [Module.Finite Bᵐᵒᵖ W]

local notation "C" => A ⊗[k] B
local notation "F" => BimoduleRightDual A V
local notation "J" => BimoduleRightDual B W
local notation "G" => GeneratorModule k A B V W
local notation "Gd" => GeneratorModule k A B F J
local notation "mkG" => GeneratorModule.mk k A B V W
local notation "mkD" => GeneratorModule.mk k A B F J

attribute [local instance 100] Algebra.TensorProduct.External.rightAction

/-- The dual generators of the two factors give all right-linear functionals on the product
generators. Both regular factors act by left multiplication. -/
def generatorDualEquiv : Gd ≃ₗ[k] BimoduleRightDual C G := by
  letI : Module.Finite Aᵐᵒᵖ A := .equiv (opLinearEquiv Aᵐᵒᵖ).symm
  letI : Module.Free Aᵐᵒᵖ A := .of_equiv (opLinearEquiv Aᵐᵒᵖ).symm
  letI : Module.Finite Bᵐᵒᵖ B := .equiv (opLinearEquiv Bᵐᵒᵖ).symm
  letI : Module.Free Bᵐᵒᵖ B := .of_equiv (opLinearEquiv Bᵐᵒᵖ).symm
  let e : G ≃ₗ[Cᵐᵒᵖ] (V ⊗[k] B) × (A ⊗[k] W) :=
    { __ := (generatorEquiv k A B V W).toAddEquiv
      map_smul' := generatorEquiv_op_smul k A B V W }
  let l := (TensorProduct.congr (LinearEquiv.refl k F)
    (AlgEquiv.moduleEndSelfOp k (A := B)).toLinearEquiv).trans (externalEquiv k A B V B)
  let r := (TensorProduct.congr (AlgEquiv.moduleEndSelfOp k (A := A)).toLinearEquiv
    (LinearEquiv.refl k J)).trans (externalEquiv k A B A W)
  exact (generatorEquiv k A B F J).trans <| (l.prodCongr r).trans <|
    (LinearMap.coprodEquiv k).trans (LinearEquiv.congrLeft C k e.symm)

local notation "e" => generatorDualEquiv k A B V W

/-- Evaluation on elementary coordinates keeps the order of the coefficients in both bases. -/
@[simp] theorem generatorDualEquiv_apply (f : F) (g : J) (a c : A) (b d : B) (v : V) (w : W) :
    e (mkD (f ⊗ₜ[k] b) (a ⊗ₜ[k] g)) (mkG (v ⊗ₜ[k] d) (c ⊗ₜ[k] w)) =
      (f v ⊗ₜ[k] (b * d)) + ((a * c) ⊗ₜ[k] g w) := by
  simp [generatorDualEquiv]

/-- A functional on the product generators reads only its first summand on a left input. -/
@[simp] theorem generatorDualEquiv_apply_left (f : F) (g : J) (a : A) (b d : B) (v : V) :
    e (mkD (f ⊗ₜ[k] b) (a ⊗ₜ[k] g)) (mkG (v ⊗ₜ[k] d) 0) = f v ⊗ₜ[k] (b * d) := by
  simpa using generatorDualEquiv_apply k A B V W f g a 0 b d v 0

/-- A functional on the product generators reads only its second summand on a right input. -/
@[simp] theorem generatorDualEquiv_apply_right (f : F) (g : J) (a c : A) (b : B) (w : W) :
    e (mkD (f ⊗ₜ[k] b) (a ⊗ₜ[k] g)) (mkG 0 (c ⊗ₜ[k] w)) = (a * c) ⊗ₜ[k] g w := by
  simpa using generatorDualEquiv_apply k A B V W f g a c b 0 0 w

/-- A dual generator from the first factor evaluates just the first coordinate. -/
@[simp] theorem generatorDualEquiv_leftGenerator (f : F) (v : V) (d : B) (c : A) (w : W) :
    e (leftGenerator k A B F J f) (mkG (v ⊗ₜ[k] d) (c ⊗ₜ[k] w)) = f v ⊗ₜ[k] d := by
  rw [leftGenerator_apply]
  simpa using generatorDualEquiv_apply k A B V W f 0 0 c 1 d v w

/-- A dual generator from the second factor evaluates just the second coordinate. -/
@[simp] theorem generatorDualEquiv_rightGenerator (g : J) (v : V) (d : B) (c : A) (w : W) :
    e (rightGenerator k A B F J g) (mkG (v ⊗ₜ[k] d) (c ⊗ₜ[k] w)) = c ⊗ₜ[k] g w := by
  rw [rightGenerator_apply]
  simpa using generatorDualEquiv_apply k A B V W 0 g 1 c 0 d v w

/-- Left scalars multiply values in the product base. -/
theorem generatorDualEquiv_smul (c : C) (z : Gd) : e (c • z) = c • e z := by
  apply LinearMap.ext
  intro x
  change e (c • z) x = c * e z x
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

variable [Module A V] [IsScalarTower k A V] [SMulCommClass A Aᵐᵒᵖ V]
  [Module B W] [IsScalarTower k B W] [SMulCommClass B Bᵐᵒᵖ W]

/-- Right scalars act on functionals by precomposition with the left action. -/
theorem generatorDualEquiv_op_smul (c : C) (z : Gd) : e (op c • z) = op c • e z := by
  apply LinearMap.ext
  intro x
  rw [op_smul_apply]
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
  [Module.Projective Aᵐᵒᵖ V] [Module.Finite Aᵐᵒᵖ V]
  [Module.Projective Bᵐᵒᵖ W] [Module.Finite Bᵐᵒᵖ W]

local notation "C" => A ⊗[k] B
local notation "G" => GeneratorModule k A B V W
local notation "Gd" => GeneratorModule k A B (BimoduleRightDual A V) (BimoduleRightDual B W)
local notation "e" => generatorDualEquiv k A B V W
local notation "tm" => BalancedTensorProduct.tmul k C

/-- Transport the balanced square of the dual generators to the square of the right dual
of the original generators. -/
def dualSquareEquiv : BalancedTensorProduct k C Gd Gd ≃ₗ[k]
    BalancedTensorProduct k C (BimoduleRightDual C G) (BimoduleRightDual C G) :=
  BalancedTensorProduct.congr e e (generatorDualEquiv_op_smul k A B V W)
    (generatorDualEquiv_smul k A B V W)

/-- A pure tensor is transported by applying the generator comparison to both factors. -/
@[simp] theorem dualSquareEquiv_tmul (x y : Gd) :
    dualSquareEquiv k A B V W (tm x y) = tm (e x) (e y) := by
  rw [dualSquareEquiv, BalancedTensorProduct.congr_tmul]

end Square

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
