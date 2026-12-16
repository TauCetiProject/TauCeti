/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.DualGenerators
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Generators
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Coefficients of the pure product pairings

Evaluating the right dual on a word from one factor and then contracting against a
functional on the other base gives the factor pairing on the corresponding coefficient
of the dual tensor. These identities use the map on dual generators directly, so neither
projectivity nor finite generation is required.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stage 29 (final Git tree
`6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open scoped TensorProduct TauCeti.BimoduleRightDual

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

open BimoduleRightDual

variable {k A B V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]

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

/-- Contracting the right base coefficient commutes with evaluating a pure left word. -/
theorem tensorComponent_tensorMap_dualSquareMap_left (z : Ud) (f : Module.Dual k B)
    (t : BalancedTensorProduct k A V V) :
    LinearMap.tensorComponent f (pair (ds z) ((F).symm ((t ⊗ₜ[k] (1 : B), 0), (0, 0)))) =
      tensorMap k A V V (LinearMap.tensorComponent f (Fd z).1.1) t := by
  induction t using BalancedTensorProduct.induction_on with
  | ha x y hx hy =>
    simpa only [← map_add, Prod.mk_add_mk, add_zero, TensorProduct.add_tmul] using
      congrArg₂ (· + ·) hx hy
  | ht v w =>
    rw [fourBlocks_symm_left_left]
    induction z using GeneratorModule.square_induction_on with
    | ha x y hx hy => simp only [map_add, LinearMap.add_apply, Prod.fst_add, hx, hy]
    | ht g b a h g' d c h' =>
      simp [leftGenerator_apply, LinearMap.smul_apply]

/-- Contracting the left base coefficient commutes with evaluating a pure right word. -/
theorem tensorComponent_tensorMap_dualSquareMap_right (z : Ud) (f : Module.Dual k A)
    (t : BalancedTensorProduct k B W W) :
    LinearMap.tensorComponent f
        (TensorProduct.comm k A B (pair (ds z) ((F).symm ((0, 0), (0, (1 : A) ⊗ₜ[k] t))))) =
      tensorMap k B W W (LinearMap.tensorComponent f (TensorProduct.comm k A _ (Fd z).2.2)) t := by
  induction t using BalancedTensorProduct.induction_on with
  | ha x y hx hy =>
    simpa only [← map_add, Prod.mk_add_mk, add_zero, TensorProduct.tmul_add] using
      congrArg₂ (· + ·) hx hy
  | ht v w =>
    rw [fourBlocks_symm_right_right]
    induction z using GeneratorModule.square_induction_on with
    | ha x y hx hy => simp only [map_add, LinearMap.add_apply, Prod.snd_add, hx, hy]
    | ht g b a h g' d c h' =>
      simp [rightGenerator_apply, LinearMap.smul_apply]

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
