/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Opposite
public import TauCeti.Algebra.Module.LinearMap.Scalars
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# The ordered dual pairing over a commutative base

Over a commutative semiring, restriction of scalars identifies the right dual with the
ordinary linear dual. Over a commutative ring, the ordered pairing on the balanced tensor
product evaluates the rightmost dual factor on the leftmost input. Two finite dual families
therefore reconstruct the tensor with the indices reversed. Such families exist for finite
projective modules even when the modules have no basis.

## Source

The pairing and reconstruction formulas adapt the unpublished `DGAInfinity-11.2-Koszulity`
formalisation by The Tau Ceti contributors, version 7, patches 25–26
(Git tree `488a30eed3701ba39a541d9160300b7a878428c7`).
-/

public noncomputable section

namespace TauCeti.BimoduleRightDual

open MulOpposite BalancedTensorProduct

section ScalarDual

variable (k V : Type*) [CommSemiring k] [AddCommMonoid V] [Module k V] [Module kᵐᵒᵖ V]
  [IsScalarTower k kᵐᵒᵖ V]

/-- The right dual over the scalar base is the ordinary linear dual. -/
def scalarDualEquiv : BimoduleRightDual k V ≃ₗ[k] Module.Dual k V :=
  (LinearMap.extendScalarsOfSurjectiveEquiv
    (R := k) (S := kᵐᵒᵖ) (M := V) (N := k)
    (MulOpposite.surjective_algebraMap k)).symm

/-- A right-linear functional gives a linear form by restriction of scalars. -/
@[simp]
theorem scalarDualEquiv_apply (f : BimoduleRightDual k V) :
    scalarDualEquiv k V f = f.restrictScalars k := by
  rw [scalarDualEquiv, LinearMap.extendScalarsOfSurjectiveEquiv_symm_apply]

/-- The inverse extends a linear form along the map to the opposite semiring. -/
@[simp]
theorem scalarDualEquiv_symm_apply (f : Module.Dual k V) :
    (scalarDualEquiv k V).symm f =
      f.extendScalarsOfSurjective (S := kᵐᵒᵖ)
        (MulOpposite.surjective_algebraMap k) := by
  rw [LinearEquiv.symm_apply_eq, scalarDualEquiv_apply,
    LinearMap.restrictScalars_extendScalarsOfSurjective]

end ScalarDual

variable (k V W : Type*) [CommRing k]
  [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsScalarTower k kᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsScalarTower k kᵐᵒᵖ W]

local notation "D" => BimoduleRightDual k
local notation "tm" => tmul k k
local notation "P" => tensorBimoduleMap k k V W

/-- Over the scalar base the second dual letter evaluates the first vector. -/
theorem tensorBimoduleMap_scalar_tmul (f : D W) (g : D V) (x : V) (y : W) :
    P (tm f g) (tm x y) = g x * f y := by
  rw [tensorBimoduleMap_tmul_tmul]
  simpa only [LinearMap.restrictScalars_apply, smul_eq_mul] using
    (f.restrictScalars k).map_smul (g x) y

/-- Dual families on both factors reconstruct an ordered tensor from its values on pairs.
The summand in position `(i, j)` uses the reversed tensor `e j ⊗ c i`. -/
theorem sum_tmul_of_dual_family {I J : Type*} [Fintype I] [Fintype J]
    (b : I → V) (c : I → D V) (hc : ∀ g : D V, ∑ i, g (b i) • c i = g)
    (d : J → W) (e : J → D W) (he : ∀ f : D W, ∑ j, f (d j) • e j = f)
    (z : BalancedTensorProduct k k (D W) (D V)) :
    ∑ i, ∑ j, P z (tm (b i) (d j)) • tm (e j) (c i) = z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht f g =>
    simp only [tensorBimoduleMap_scalar_tmul, mul_smul]
    conv_rhs => rw [← he f, ← hc g]
    simp only [← BalancedTensorProduct.mk_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.smul_sum]
  | ha x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]

end TauCeti.BimoduleRightDual
