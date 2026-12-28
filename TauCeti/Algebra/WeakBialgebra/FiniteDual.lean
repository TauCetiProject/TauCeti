/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality
public import TauCeti.Algebra.WeakBialgebra.Basic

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

section Pairing

variable [Algebra R A]

-- Evaluate a triple tensor by contracting from the right. For the two orders of the
-- weak unit product, only the order of multiplication in the middle leg changes.
private theorem pair_unit_products (f g h : ConvolutionDual R A) (u v : A ⊗[R] A) :
    let L := TensorProduct.assoc R A A A (u ⊗ₜ[R] 1)
    let P := (1 : A) ⊗ₜ[R] v
    let x := TensorProduct.lid R A (f.ofConv.rTensor A u)
    let y := tensorComponent h.ofConv v
    let pair := f.ofConv ∘ₗ tensorComponent g.ofConv ∘ₗ (tensorComponent h.ofConv).lTensor A
    pair (L * P) = g.ofConv (x * y) ∧ pair (P * L) = g.ofConv (y * x) := by
  dsimp only
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [add_tmul, map_add, add_mul, mul_add, hu.1, hu.2, hu'.1, hu'.2, and_self]
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
      simp only [tmul_add, map_add, add_mul, mul_add, hv.1, hv.2, hv'.1, hv'.2, and_self]
    | tmul c d =>
      simp [mul_comm, mul_left_comm]

variable [Module.Finite R A] [Module.Projective R A]

private theorem triple_ext {s t : ConvolutionDual R A ⊗[R]
    (ConvolutionDual R A ⊗[R] ConvolutionDual R A)}
    (h : ∀ a b c : A,
      let pair := (evalAlgEquiv R A a).ofConv ∘ₗ tensorComponent (evalAlgEquiv R A b).ofConv ∘ₗ
        (tensorComponent (evalAlgEquiv R A c).ofConv).lTensor (ConvolutionDual R A)
      pair s = pair t) : s = t := by
  apply (TensorProduct.assoc R _ _ _).symm.injective
  apply tensor_eq_of_forall_tensorComponent_evalAlgEquiv_eq
  intro c
  apply tensor_eq_of_forall_tensorComponent_evalAlgEquiv_eq
  intro b
  apply WithConv.ofConv_injective
  ext a
  simpa only [LinearMap.comp_apply, evalAlgEquiv_apply_apply,
    LinearMap.tensorComponent_assoc_symm] using h a b c

-- Pairing the dual coproduct with evaluations at x and y gives multiplication in A.
private theorem mul_map_eval_comul (g : ConvolutionDual R A) (x y : A) :
    LinearMap.mul' R R (TensorProduct.map (evalAlgEquiv R A x).ofConv
      (evalAlgEquiv R A y).ofConv (comul g)) = g.ofConv (x * y) := by
  rw [← LinearMap.convMul_apply, ← map_mul, evalAlgEquiv_apply_apply]

end Pairing

section Convolution

variable [Algebra R A] [Coalgebra R A]

private theorem pair_comul (f g h : ConvolutionDual R A) :
    (f.ofConv ∘ₗ tensorComponent g.ofConv ∘ₗ (tensorComponent h.ofConv).lTensor A)
      (comul.lTensor A (comul (R := R) (1 : A))) = (f * g * h).ofConv 1 := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.tensorComponent_lTensor_comul,
    mul_assoc, LinearMap.convMul_eq_comp_tensorComponent f, LinearMap.comp_apply,
    LinearMap.comp_apply]

variable [Module.Finite R A] [Module.Projective R A]

private theorem eval_lid (a : A) :
    TensorProduct.lid R (ConvolutionDual R A) ((evalAlgEquiv R A a).ofConv.rTensor _
      (comul (R := R) (1 : ConvolutionDual R A))) =
      toConv (counit ∘ₗ LinearMap.mulLeft R a) := by
  apply WithConv.ofConv_injective
  ext b
  simpa only [← map_mul, evalAlgEquiv_apply_apply, LinearMap.ofConv_one_eq_counit,
    ofConv_toConv, LinearMap.comp_apply, LinearMap.mulLeft_apply] using
    (mul_apply_eq_rTensor (evalAlgEquiv R A a) (evalAlgEquiv R A b) 1).symm

private theorem eval_tensorComponent (c : A) :
    tensorComponent (evalAlgEquiv R A c).ofConv (comul (R := R) (1 : ConvolutionDual R A)) =
      toConv (counit ∘ₗ LinearMap.mulRight R c) := by
  apply WithConv.ofConv_injective
  ext b
  simpa only [← map_mul, evalAlgEquiv_apply_apply, LinearMap.ofConv_one_eq_counit,
    ofConv_toConv, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.tensorComponent_def, LinearEquiv.coe_toLinearMap] using
    (mul_apply_eq_lTensor (evalAlgEquiv R A b) (evalAlgEquiv R A c) 1).symm

private theorem counit_comp_mulLeft (f : ConvolutionDual R A) :
    counit ∘ₗ LinearMap.mulLeft R f =
      (evalAlgEquiv R A (TensorProduct.lid R A (f.ofConv.rTensor A (comul 1)))).ofConv := by
  ext g
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, counit_apply, evalAlgEquiv_apply_apply,
    mul_apply_eq_rTensor]

private theorem counit_comp_mulRight (h : ConvolutionDual R A) :
    counit ∘ₗ LinearMap.mulRight R h =
      (evalAlgEquiv R A (tensorComponent h.ofConv (comul 1))).ofConv := by
  ext g
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, counit_apply, evalAlgEquiv_apply_apply,
    LinearMap.convMul_eq_comp_tensorComponent, LinearMap.comp_apply, LinearMap.comp_apply]

end Convolution

section WeakBialgebra

open WeakBialgebra
open scoped Coalgebra

variable [WeakBialgebra R A] [Module.Finite R A] [Module.Projective R A]

private theorem comul_convMul (f g : ConvolutionDual R A) :
    comul (R := R) (f * g) = comul f * comul g := by
  -- Multiplication intertwines coproducts but need not preserve the counit.
  have hm : TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R A) ∘ₗ comul =
      comul ∘ₗ LinearMap.mul' R A := by
    ext a b
    simp [← (ℛ R a).eq, ← (ℛ R b).eq, TensorProduct.sum_tmul]
    simp [TensorProduct.tmul_sum, Finset.sum_mul_sum]
  apply (WithConv.mulTensorEquiv R A A).injective
  simp only [mulTensorEquiv_mul, mulTensorEquiv_comul, LinearMap.convMul_def,
    TensorProduct.map_comp, LinearMap.comp_assoc, hm]

/-- The convolution dual of a finite projective weak bialgebra, with coproduct dual to
multiplication and counit given by evaluation at one. -/
noncomputable instance instWeakBialgebra : WeakBialgebra R (ConvolutionDual R A) where
  comul_mul := by exact comul_convMul
  counit_mul_mul f g h := by
    rw [counit_apply, counit_comp_mulLeft, counit_comp_mulRight, mul_map_eval_comul,
      ← pair_comul, lTensor_comul_comul_one]
    exact (pair_unit_products f g h _ _).1
  counit_mul_mul_swap f g h := by
    rw [counit_apply, counit_comp_mulLeft, counit_comp_mulRight, mul_map_eval_comul,
      ← pair_comul, lTensor_comul_comul_one_swap]
    exact (pair_unit_products f g h _ _).2
  lTensor_comul_comul_one := by
    apply triple_ext
    intro a b c
    dsimp only
    rw [pair_comul, (pair_unit_products _ _ _ _ _).1]
    simpa only [← map_mul, evalAlgEquiv_apply_apply, LinearMap.ofConv_one_eq_counit,
      eval_lid, eval_tensorComponent, LinearMap.convMul_apply, ofConv_toConv] using
      counit_mul_mul a b c
  lTensor_comul_comul_one_swap := by
    apply triple_ext
    intro a b c
    dsimp only
    rw [pair_comul, (pair_unit_products _ _ _ _ _).2]
    simpa only [← map_mul, evalAlgEquiv_apply_apply, LinearMap.ofConv_one_eq_counit,
      eval_lid, eval_tensorComponent, LinearMap.convMul_apply, ofConv_toConv] using
      counit_mul_mul_swap a b c

/-- The target counital map of the dual is the transpose of the target counital map. -/
@[simp]
theorem targetCounit_apply_apply (f : ConvolutionDual R A) (a : A) :
    (targetCounit R f).ofConv a = f.ofConv (targetCounit R a) := by
  have e : targetCounit R f = TensorProduct.lid R _
      ((counit ∘ₗ LinearMap.mulRight R f).rTensor _ (comul (R := R) 1)) := by
    rw [targetCounit_apply]
    generalize comul (R := R) (1 : ConvolutionDual R A) = t
    induction t with
    | tmul x y => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  rw [e, counit_comp_mulRight, eval_lid, ofConv_toConv, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, targetCounit_apply]
  simp [← (ℛ R (1 : A)).eq, Finset.sum_mul, mul_comm]

/-- The source counital map of the dual is the transpose of the source counital map. -/
@[simp]
theorem sourceCounit_apply_apply (f : ConvolutionDual R A) (a : A) :
    (sourceCounit R f).ofConv a = f.ofConv (sourceCounit R a) := by
  have e : sourceCounit R f = tensorComponent (counit ∘ₗ LinearMap.mulLeft R f)
      (comul (R := R) 1) := by
    rw [sourceCounit_apply]
    generalize comul (R := R) (1 : ConvolutionDual R A) = t
    induction t with
    | tmul x y => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  rw [e, counit_comp_mulLeft, eval_tensorComponent, ofConv_toConv, LinearMap.comp_apply,
    LinearMap.mulRight_apply, sourceCounit_apply]
  simp [← (ℛ R (1 : A)).eq, Finset.mul_sum, mul_comm]

end WeakBialgebra

end TauCeti.ConvolutionDual
