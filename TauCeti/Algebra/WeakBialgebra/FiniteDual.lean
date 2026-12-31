/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Convolution
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality
public import TauCeti.Algebra.WeakBialgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Contraction

/-!
# Finite duals of weak bialgebras

The convolution dual of a finite projective weak bialgebra is a weak bialgebra.
The two weak unit equations transpose to the two weak counit equations and conversely.
The target and source counital maps each transpose to the corresponding map on the dual.
These identities allow the antipode axioms to be dualized without any choice of basis.

We use the coalgebra and tensor pairing of `TauCeti.ConvolutionDual`, as for ordinary
bialgebras. The multiplicativity argument adapts `ConvolutionDual.instBialgebra` and
Mathlib's `Bialgebra.mulCoalgHom` to multiplication that need not preserve the counit.

## References

* G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2.
-/

public section

open Coalgebra TensorProduct WithConv
open LinearMap (tensorComponent)

namespace TauCeti.ConvolutionDual

variable {R A : Type*} [CommSemiring R] [Semiring A]

section WeakBialgebra

open WeakBialgebra
open scoped Coalgebra

variable [WeakBialgebra R A] [Module.Finite R A] [Module.Projective R A]

private theorem comul_convMul (f g : ConvolutionDual R A) :
    comul (R := R) (f * g) = comul f * comul g := by
  -- Multiplication intertwines coproducts but need not preserve the counit.
  have hm : TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R A) ∘ₗ comul =
      comul ∘ₗ LinearMap.mul' R A := by
    refine TensorProduct.ext' fun a b ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.comul_tmul,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq, LinearMap.mul'_apply,
      WeakBialgebra.comul_mul]
    simpa only [LinearMap.comp_apply, LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap] using
      (LinearMap.congr_fun LinearMap.mul'_tensor (comul a ⊗ₜ[R] comul b)).symm
  apply (WithConv.mulTensorEquiv R A A).injective
  simp only [mulTensorEquiv_mul, mulTensorEquiv_comul, LinearMap.convMul_def,
    TensorProduct.map_comp, LinearMap.comp_assoc, hm]

/-- The convolution dual of a finite projective weak bialgebra, with coproduct dual to
multiplication and counit given by evaluation at one. -/
noncomputable instance instWeakBialgebra : WeakBialgebra R (ConvolutionDual R A) where
  comul_mul := by exact comul_convMul
  counit_mul_mul f g h := by
    rw [counit_apply, counit_comp_mulLeft, counit_comp_mulRight, mul_map_eval_comul,
      mul_assoc, ← pair_comul, lTensor_comul_comul_one]
    exact (f.ofConv.apply_tensorComponent_unit_products g.ofConv h.ofConv _ _).1
  counit_mul_mul_swap f g h := by
    rw [counit_apply, counit_comp_mulLeft, counit_comp_mulRight, mul_map_eval_comul,
      mul_assoc, ← pair_comul, lTensor_comul_comul_one_swap]
    exact (f.ofConv.apply_tensorComponent_unit_products g.ofConv h.ofConv _ _).2
  lTensor_comul_comul_one := by
    apply triple_ext
    intro a b c
    simp only [← ofConv_evalAlgEquiv]
    rw [pair_comul, ← mul_assoc, (LinearMap.apply_tensorComponent_unit_products _ _ _ _ _).1]
    simpa only [← map_mul, evalAlgEquiv_apply_apply, LinearMap.ofConv_one_eq_counit,
      eval_lid, eval_tensorComponent, LinearMap.convMul_apply, ofConv_toConv] using
      counit_mul_mul a b c
  lTensor_comul_comul_one_swap := by
    apply triple_ext
    intro a b c
    simp only [← ofConv_evalAlgEquiv]
    rw [pair_comul, ← mul_assoc, (LinearMap.apply_tensorComponent_unit_products _ _ _ _ _).2]
    simpa only [← map_mul, evalAlgEquiv_apply_apply, LinearMap.ofConv_one_eq_counit,
      eval_lid, eval_tensorComponent, LinearMap.convMul_apply, ofConv_toConv] using
      counit_mul_mul_swap a b c

/-- The target counital map of the dual is the transpose of the target counital map. -/
@[simp, grind =]
theorem targetCounit_apply_apply (f : ConvolutionDual R A) (a : A) :
    (targetCounit R f).ofConv a = f.ofConv (targetCounit R a) := by
  have e : targetCounit R f = TensorProduct.lid R _
      ((counit ∘ₗ LinearMap.mulRight R f).rTensor _ (comul (R := R) 1)) := by
    simp [targetCounit_apply, ← (ℛ R (1 : ConvolutionDual R A)).eq, Finset.sum_mul]
  rw [e, counit_comp_mulRight, eval_lid, targetCounit_apply]
  simp [← (ℛ R (1 : A)).eq, Finset.sum_mul, mul_comm]

/-- The source counital map of the dual is the transpose of the source counital map. -/
@[simp, grind =]
theorem sourceCounit_apply_apply (f : ConvolutionDual R A) (a : A) :
    (sourceCounit R f).ofConv a = f.ofConv (sourceCounit R a) := by
  have e : sourceCounit R f = tensorComponent (counit ∘ₗ LinearMap.mulLeft R f)
      (comul (R := R) 1) := by
    simp [sourceCounit_apply, ← (ℛ R (1 : ConvolutionDual R A)).eq, Finset.mul_sum]
  rw [e, counit_comp_mulLeft, eval_tensorComponent, sourceCounit_apply]
  simp [← (ℛ R (1 : A)).eq, Finset.mul_sum, mul_comm]

end WeakBialgebra

end TauCeti.ConvolutionDual
