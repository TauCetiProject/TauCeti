/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.Coalgebra.Convolution.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# The finite dual of a Hopf algebra

For a finite projective bialgebra `H` over a commutative semiring `k`, the linear dual carries the
transposed bialgebra structure. Its multiplication is convolution, while its comultiplication and
counit are characterized by

```text
Delta(phi)(x tensor y) = phi (x * y),        epsilon(phi) = phi(1).
```

If `H` is a Hopf algebra, precomposition with its antipode is the antipode of the dual. This is
the algebraic construction underlying Cartier duality for finite locally free commutative group
schemes. The present file builds the finite locally free Hopf dual over a general affine base; the
scheme-level duality remains a separate step.

## Main declarations

* `TauCeti.ConvolutionDual`: the convolution algebra on the linear dual.
* `TauCeti.ConvolutionDual.contractionEquiv`: tensors in `M ⊗[k] H` as linear maps from the
  convolution dual of a finite projective module `H` to `M`.
* `TauCeti.ConvolutionDual.evalAlgEquiv`: evaluation identifies a finite projective algebra with
  the convolution algebra of its dual coalgebra.
* `TauCeti.ConvolutionDual.submodule_eq_top_of_forall_ofConv_eq_zero`: a submodule of a space
  covered by finite duals is everything once it separates the points of the predual spaces.
* `TauCeti.ConvolutionDual.dualDistribEquiv`: tensors of functionals as functionals on the tensor
  square, with `TauCeti.ConvolutionDual.ofConv_mulTensorEquiv` for the comparison with
  `WithConv.mulTensorEquiv`.
* `TauCeti.ConvolutionDual.instBialgebra`: the bialgebra obtained by transposing multiplication and
  unit.
* `TauCeti.ConvolutionDual.instHopfAlgebra`: the Hopf structure obtained by transposing the
  antipode.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v

/-- The linear dual, wrapped to select convolution multiplication when a coalgebra structure is
available.

The `WithConv` wrapper selects Mathlib's convolution multiplication on linear maps. -/
abbrev ConvolutionDual (k : Type u) (H : Type v) [CommSemiring k] [AddCommMonoid H]
    [Module k H] : Type _ :=
  WithConv (Module.Dual k H)

namespace ConvolutionDual

section Evaluation

variable {k : Type u} {H : Type v} [CommSemiring k] [AddCommMonoid H] [Module k H]
  [CoalgebraStruct k H]

open scoped _root_.Coalgebra

/-- Evaluate convolution by contracting the first coproduct factor before applying the second
functional. -/
theorem mul_apply_eq_rTensor (φ ψ : ConvolutionDual k H) (h : H) :
    (φ * ψ) h = ψ.ofConv (TensorProduct.lid k H (φ.ofConv.rTensor H (Coalgebra.comul h))) := by
  simp [← (ℛ k h).eq, (ℛ k h).convMul_apply]

/-- Evaluate convolution by contracting the second coproduct factor before applying the first
functional. -/
theorem mul_apply_eq_lTensor (φ ψ : ConvolutionDual k H) (h : H) :
    (φ * ψ) h = φ.ofConv (TensorProduct.rid k H (ψ.ofConv.lTensor H (Coalgebra.comul h))) := by
  simp [← (ℛ k h).eq, (ℛ k h).convMul_apply, mul_comm]

end Evaluation

/-- The convolution dual of a finite projective module is finite. -/
noncomputable instance instFinite (k : Type u) (H : Type v) [CommSemiring k]
    [AddCommMonoid H] [Module k H] [Module.Finite k H] [Module.Projective k H] :
    Module.Finite k (ConvolutionDual k H) := by
  exact Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm

/-- The convolution dual of a finite projective module is projective. -/
noncomputable instance instProjective (k : Type u) (H : Type v) [CommSemiring k]
    [AddCommMonoid H] [Module k H] [Module.Finite k H] [Module.Projective k H] :
    Module.Projective k (ConvolutionDual k H) := by
  exact Module.Projective.of_equiv (WithConv.linearEquiv k (Module.Dual k H)).symm

section LinearAlgebra

variable (k : Type u) (H : Type v) [CommSemiring k] [AddCommMonoid H] [Module k H]
  [Module.Finite k H] [Module.Projective k H]

/-- A tensor of finite-dual functionals is equivalently a functional on the tensor square.

This is `WithConv.mulTensorEquiv` without the convolution wrapper on the target. -/
noncomputable def dualDistribEquiv :
    ConvolutionDual k H ⊗[k] ConvolutionDual k H ≃ₗ[k] Module.Dual k (H ⊗[k] H) :=
  (WithConv.mulTensorEquiv k H H).trans (WithConv.linearEquiv k _)

/-- A pure tensor of finite-dual functionals evaluates componentwise. -/
@[simp, grind =]
theorem dualDistribEquiv_tmul_apply (phi psi : ConvolutionDual k H) (x y : H) :
    dualDistribEquiv k H (phi ⊗ₜ[k] psi) (x ⊗ₜ[k] y) =
      phi.ofConv x * psi.ofConv y := by
  simp [dualDistribEquiv]

/-- Evaluate three finite-dual functionals on a right-associated triple tensor. -/
private noncomputable def evalTripleEquiv :
    ConvolutionDual k H ⊗[k] (ConvolutionDual k H ⊗[k] ConvolutionDual k H) ≃ₗ[k]
      Module.Dual k (H ⊗[k] (H ⊗[k] H)) :=
  (TensorProduct.congr (WithConv.linearEquiv k _) (dualDistribEquiv k H)).trans
    (TensorProduct.dualDistribEquiv k H (H ⊗[k] H))

private theorem evalTripleEquiv_tmul_tmul_apply
    (phi psi chi : ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H (phi ⊗ₜ[k] (psi ⊗ₜ[k] chi)) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      phi.ofConv x * (psi.ofConv y * chi.ofConv z) := by
  simp [evalTripleEquiv, mul_comm]

private theorem evalTripleEquiv_tmul_apply
    (phi : ConvolutionDual k H) (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H (phi ⊗ₜ[k] w) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      phi.ofConv x * dualDistribEquiv k H w (y ⊗ₜ[k] z) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, mul_add]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul psi chi => rw [evalTripleEquiv_tmul_tmul_apply, dualDistribEquiv_tmul_apply]

private theorem evalTripleEquiv_assoc_tmul_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (chi : ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H ((TensorProduct.assoc k _ _ _).toLinearMap (w ⊗ₜ[k] chi))
        (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      dualDistribEquiv k H w (x ⊗ₜ[k] y) * chi.ofConv z := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, add_mul]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
        evalTripleEquiv_tmul_tmul_apply, dualDistribEquiv_tmul_apply, mul_assoc]

/-- The comparison `WithConv.mulTensorEquiv` of duals is `dualDistribEquiv`, up to the convolution
wrapper on the target. -/
@[simp]
theorem ofConv_mulTensorEquiv (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) :
    (WithConv.mulTensorEquiv k H H w).ofConv = dualDistribEquiv k H w := by
  rw [dualDistribEquiv, LinearEquiv.trans_apply, WithConv.linearEquiv_apply]

private theorem dualDistribEquiv_comm_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y : H) :
    dualDistribEquiv k H (TensorProduct.comm k _ _ w) (x ⊗ₜ[k] y) =
      dualDistribEquiv k H w (y ⊗ₜ[k] x) := by
  induction w with
  | tmul phi psi => simp [mul_comm]
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]

end LinearAlgebra

section Contraction

variable {k M A : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M] [AddCommMonoid A]
  [Module k A] [Module.Finite k A] [Module.Projective k A]

/-- For a finite projective module `A`, tensors in `M ⊗[k] A` are the linear maps from the
convolution dual of `A` to `M`, by contraction of the second factor. This is
`LinearMap.tensorComponentEquiv` across the convolution wrapper. -/
noncomputable def contractionEquiv : M ⊗[k] A ≃ₗ[k] (ConvolutionDual k A →ₗ[k] M) :=
  LinearMap.tensorComponentEquiv ≪≫ₗ
    LinearEquiv.arrowCongr (WithConv.linearEquiv k (Module.Dual k A)).symm (.refl k M)

/-- The linear map of a tensor contracts its second factor. -/
@[simp]
theorem contractionEquiv_apply (θ : M ⊗[k] A) (φ : ConvolutionDual k A) :
    contractionEquiv θ φ = LinearMap.tensorComponent φ.ofConv θ := by
  simp [contractionEquiv, LinearEquiv.arrowCongr_apply]

/-- Contracting the tensor of a linear map evaluates the map. -/
@[simp]
theorem tensorComponent_contractionEquiv_symm (f : ConvolutionDual k A →ₗ[k] M)
    (φ : ConvolutionDual k A) :
    LinearMap.tensorComponent φ.ofConv (contractionEquiv.symm f) = f φ := by
  rw [← contractionEquiv_apply, LinearEquiv.apply_symm_apply]

end Contraction

section Coalgebra

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [Algebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The comultiplication and counit on the finite dual, obtained by transposing multiplication
and unit on the original algebra. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct k (ConvolutionDual k H) where
  comul := (dualDistribEquiv k H).symm.toLinearMap ∘ₗ
    (LinearMap.mul' k H).dualMap ∘ₗ (WithConv.linearEquiv k _).toLinearMap
  counit := LinearMap.applyₗ (1 : H) ∘ₗ (WithConv.linearEquiv k _).toLinearMap

/-- Evaluating the finite-dual comultiplication gives the transpose of multiplication on `H`. -/
@[simp, grind =]
theorem dualDistribEquiv_comul (phi : ConvolutionDual k H) :
    dualDistribEquiv k H (Coalgebra.comul phi) =
      phi.ofConv.comp (LinearMap.mul' k H) := by
  simp [CoalgebraStruct.comul, LinearMap.dualMap_apply']

/-- Pointwise form of the characteristic equation for the finite-dual comultiplication. -/
@[grind =]
theorem dualDistribEquiv_comul_apply (phi : ConvolutionDual k H) (x y : H) :
    dualDistribEquiv k H (Coalgebra.comul phi) (x ⊗ₜ[k] y) =
      phi.ofConv (x * y) := by
  rw [dualDistribEquiv_comul]
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply]

/-- The finite-dual counit is evaluation at one. -/
@[simp, grind =]
theorem counit_apply (phi : ConvolutionDual k H) :
    Coalgebra.counit (R := k) phi = phi.ofConv 1 := by
  simp [CoalgebraStruct.counit]

private theorem evalTripleEquiv_assoc_comul_rTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H
        ((TensorProduct.assoc k _ _ _).toLinearMap
          ((Coalgebra.comul (R := k) (A := ConvolutionDual k H)).rTensor _ w))
        (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      dualDistribEquiv k H w ((x * y) ⊗ₜ[k] z) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.rTensor_tmul, evalTripleEquiv_assoc_tmul_apply,
        dualDistribEquiv_comul_apply, dualDistribEquiv_tmul_apply]

private theorem evalTripleEquiv_comul_lTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x y z : H) :
    evalTripleEquiv k H
        ((Coalgebra.comul (R := k) (A := ConvolutionDual k H)).lTensor _ w)
        (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      dualDistribEquiv k H w (x ⊗ₜ[k] (y * z)) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.lTensor_tmul, evalTripleEquiv_tmul_apply,
        dualDistribEquiv_comul_apply, dualDistribEquiv_tmul_apply]

private theorem lid_counit_rTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x : H) :
    ((TensorProduct.lid k (ConvolutionDual k H))
        ((Coalgebra.counit (R := k) (A := ConvolutionDual k H)).rTensor _ w)).ofConv x =
      dualDistribEquiv k H w ((1 : H) ⊗ₜ[k] x) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, dualDistribEquiv_tmul_apply,
        WithConv.ofConv_smul, LinearMap.smul_apply, counit_apply]
      simp only [smul_eq_mul]

private theorem rid_counit_lTensor_apply
    (w : ConvolutionDual k H ⊗[k] ConvolutionDual k H) (x : H) :
    ((TensorProduct.rid k (ConvolutionDual k H))
        ((Coalgebra.counit (R := k) (A := ConvolutionDual k H)).lTensor _ w)).ofConv x =
      dualDistribEquiv k H w (x ⊗ₜ[k] (1 : H)) := by
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, WithConv.ofConv_add, LinearMap.add_apply]
        using congrArg₂ (· + ·) hw₁ hw₂
  | tmul phi psi =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, dualDistribEquiv_tmul_apply,
        WithConv.ofConv_smul, LinearMap.smul_apply, counit_apply]
      simp only [smul_eq_mul, mul_comm]

/-- The coalgebra structure on the finite dual, obtained by transposing multiplication and unit
on the original algebra. -/
noncomputable instance instCoalgebra : Coalgebra k (ConvolutionDual k H) where
  coassoc := by
    ext phi
    apply (evalTripleEquiv k H).injective
    apply TensorProduct.ext_threefold'
    intro x y z
    simp only [LinearMap.comp_apply]
    rw [evalTripleEquiv_assoc_comul_rTensor_apply, evalTripleEquiv_comul_lTensor_apply]
    simp [mul_assoc]
  rTensor_counit_comp_comul := by
    ext phi
    apply (TensorProduct.lid k (ConvolutionDual k H)).injective
    apply WithConv.ofConv_injective
    ext x
    rw [LinearMap.comp_apply, lid_counit_rTensor_apply, dualDistribEquiv_comul_apply]
    simp only [one_mul, TensorProduct.lid_tmul, TensorProduct.mk_apply, one_smul]
  lTensor_counit_comp_comul := by
    ext phi
    apply (TensorProduct.rid k (ConvolutionDual k H)).injective
    apply WithConv.ofConv_injective
    ext x
    rw [LinearMap.comp_apply, rid_counit_lTensor_apply, dualDistribEquiv_comul_apply]
    simp only [mul_one, TensorProduct.rid_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, one_smul]

/-- The comparison `WithConv.mulTensorEquiv` of duals sends the finite-dual comultiplication of
`phi` to the transpose of multiplication on `H`, as an element of the convolution algebra. -/
theorem mulTensorEquiv_comul (phi : ConvolutionDual k H) :
    WithConv.mulTensorEquiv k H H (Coalgebra.comul phi) =
      WithConv.toConv (phi.ofConv.comp (LinearMap.mul' k H)) := by
  apply WithConv.ofConv_injective
  rw [ofConv_mulTensorEquiv, dualDistribEquiv_comul]

end Coalgebra

section AlgebraEvaluation

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [Algebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- Evaluation into the double convolution dual as a linear equivalence. -/
private noncomputable def evalLinearEquiv :
    H ≃ₗ[k] ConvolutionDual k (ConvolutionDual k H) :=
  (Module.evalEquiv k H).trans
    ((WithConv.linearEquiv k (Module.Dual k H)).dualMap.trans
      (WithConv.linearEquiv k (Module.Dual k (ConvolutionDual k H))).symm)

private theorem evalLinearEquiv_apply_apply (x : H) (phi : ConvolutionDual k H) :
    (evalLinearEquiv k H x).ofConv phi = phi.ofConv x :=
  (rfl)

/-- **A finite projective algebra is canonically isomorphic to the convolution algebra of its
dual coalgebra.**

The dual `ConvolutionDual k H` of a finite projective algebra `H` is a coalgebra, and the
equivalence sends `x` to evaluation at `x`. Only the algebra structure of `H` is used. -/
noncomputable def evalAlgEquiv : H ≃ₐ[k] ConvolutionDual k (ConvolutionDual k H) :=
  AlgEquiv.ofLinearEquiv (evalLinearEquiv k H)
    (fun x y ↦ by
      apply WithConv.ofConv_injective
      ext phi
      rw [evalLinearEquiv_apply_apply]
      symm
      calc
        ((evalLinearEquiv k H x) * (evalLinearEquiv k H y)).ofConv phi =
            dualDistribEquiv k H (Coalgebra.comul phi) (x ⊗ₜ[k] y) := by
          rw [LinearMap.convMul_apply]
          generalize Coalgebra.comul (R := k) phi = z
          induction z using TensorProduct.inductionOn with
          | add z₁ z₂ hz₁ hz₂ =>
              simpa only [map_add, LinearMap.add_apply] using
                congrArg₂ (fun a b => a + b) hz₁ hz₂
          | tmul a b => simp [evalLinearEquiv_apply_apply]
        _ = phi.ofConv (x * y) := dualDistribEquiv_comul_apply k H phi x y)

/-- The double-dual algebra equivalence evaluates a functional at the original element. -/
@[simp, grind =]
theorem evalAlgEquiv_apply_apply (x : H) (phi : ConvolutionDual k H) :
    (evalAlgEquiv k H x).ofConv phi = phi.ofConv x :=
  (rfl)

/-- Forgetting the convolution product identifies algebra evaluation with module evaluation
on the underlying dual. -/
theorem ofConv_evalAlgEquiv (x : H) :
    (evalAlgEquiv k H x).ofConv =
      Module.Dual.eval k H x ∘ₗ (WithConv.linearEquiv k _).toLinearMap := by
  ext φ
  simp

/-- The inverse double-dual algebra equivalence is characterized by evaluation. -/
@[simp, grind =]
theorem evalAlgEquiv_symm_apply_apply
    (Phi : ConvolutionDual k (ConvolutionDual k H)) (phi : ConvolutionDual k H) :
    phi.ofConv ((evalAlgEquiv k H).symm Phi) = Phi.ofConv phi := by
  rw [← evalAlgEquiv_apply_apply]
  simp

variable {k H}

/-- Pairing the dual coproduct with evaluations at `x` and `y` evaluates the functional
at their product. -/
@[simp, grind =]
theorem mul_map_eval_comul (φ : ConvolutionDual k H) (x y : H) :
    LinearMap.mul' k k (TensorProduct.map (evalAlgEquiv k H x).ofConv
      (evalAlgEquiv k H y).ofConv (Coalgebra.comul φ)) = φ.ofConv (x * y) := by
  rw [← LinearMap.convMul_apply, ← map_mul, evalAlgEquiv_apply_apply]

open _root_.Coalgebra WithConv
open LinearMap (tensorComponent)

/-- Evaluating the first factor of the dual coproduct of `φ` at `a` gives `b ↦ φ (a * b)`. -/
@[simp, grind =]
theorem eval_lid (φ : ConvolutionDual k H) (a : H) :
    TensorProduct.lid k (ConvolutionDual k H) ((evalAlgEquiv k H a).ofConv.rTensor _ (comul φ)) =
      toConv (φ.ofConv ∘ₗ LinearMap.mulLeft k a) := by
  apply WithConv.ofConv_injective
  ext b
  simpa only [← map_mul, evalAlgEquiv_apply_apply, ofConv_toConv,
    LinearMap.comp_apply, LinearMap.mulLeft_apply] using
    (mul_apply_eq_rTensor (evalAlgEquiv k H a) (evalAlgEquiv k H b) φ).symm

/-- Evaluating the second factor of the dual coproduct of `φ` at `c` gives `b ↦ φ (b * c)`. -/
@[simp, grind =]
theorem eval_tensorComponent (φ : ConvolutionDual k H) (c : H) :
    tensorComponent (evalAlgEquiv k H c).ofConv (comul φ) =
      toConv (φ.ofConv ∘ₗ LinearMap.mulRight k c) := by
  apply WithConv.ofConv_injective
  ext b
  simpa only [← map_mul, evalAlgEquiv_apply_apply, ofConv_toConv,
    LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.tensorComponent_def, LinearEquiv.coe_toLinearMap] using
    (mul_apply_eq_lTensor (evalAlgEquiv k H b) (evalAlgEquiv k H c) φ).symm

end AlgebraEvaluation

section Counit

open _root_.Coalgebra WithConv
open LinearMap (tensorComponent)

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
variable [CoalgebraStruct R A] [Module.Finite R A] [Module.Projective R A]

/-- The dual counit after left multiplication by `f` evaluates at the contraction of
the first factor of the unit coproduct by `f`. -/
theorem counit_comp_mulLeft (f : ConvolutionDual R A) :
    counit ∘ₗ LinearMap.mulLeft R f =
      (evalAlgEquiv R A (TensorProduct.lid R A (f.ofConv.rTensor A (comul 1)))).ofConv := by
  ext g
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, counit_apply,
    evalAlgEquiv_apply_apply, mul_apply_eq_rTensor]

/-- The dual counit after right multiplication by `h` evaluates at the contraction of
the second factor of the unit coproduct by `h`. -/
theorem counit_comp_mulRight (h : ConvolutionDual R A) :
    counit ∘ₗ LinearMap.mulRight R h =
      (evalAlgEquiv R A (tensorComponent h.ofConv (comul 1))).ofConv := by
  ext g
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, counit_apply,
    evalAlgEquiv_apply_apply, LinearMap.convMul_eq_comp_tensorComponent]

end Counit

section Spanning

/-- **Separating submodules of a union of finite duals are everything.** Let
`t i : ConvolutionDual K (A i) → C` be linear maps from the duals of finite-dimensional spaces
`A i` that together cover `C`, and let `P` be a submodule of `C`. If for every `i` the only
`a ∈ A i` killed by all functionals `x` with `t i x ∈ P` is `a = 0`, then `P = ⊤`. -/
theorem submodule_eq_top_of_forall_ofConv_eq_zero {K : Type*} [Field K] {ι : Type*}
    {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, FiniteDimensional K (A i)] {C : Type*} [AddCommGroup C] [Module K C]
    (t : ∀ i, ConvolutionDual K (A i) →ₗ[K] C) (ht : ∀ c, ∃ i x, t i x = c)
    {P : Submodule K C} (hP : ∀ i (a : A i), (∀ x, t i x ∈ P → x.ofConv a = 0) → a = 0) :
    P = ⊤ := by
  by_contra hn
  obtain ⟨f, hf, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  apply hf
  ext c
  obtain ⟨i, x, rfl⟩ := ht c
  -- The functional `f` restricted to the stage `i` is evaluation at some `a ∈ A i`, and `a`
  -- is killed by every functional mapping into `P`.
  obtain ⟨a, ha⟩ := (Module.evalEquiv K (A i)).surjective
    (f ∘ₗ t i ∘ₗ (WithConv.linearEquiv K _).symm.toLinearMap)
  have heval (z : ConvolutionDual K (A i)) : z.ofConv a = f (t i z) :=
    LinearMap.congr_fun ha z.ofConv
  rw [LinearMap.zero_apply, ← heval, hP i a fun z hz ↦ (heval z).trans
    ((Submodule.mem_bot K).1 (hzero ▸ Submodule.mem_map_of_mem hz)), map_zero]

end Spanning

section Convolution

open _root_.Coalgebra WithConv
open scoped _root_.Coalgebra

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [AddCommMonoid B] [Module R B] [Module.Finite R B] [Module.Projective R B]

/-- Convolving a tensor of transposed maps pairs the original tensor with the mapped
coproduct, preserving the order of the factors. -/
theorem ofConv_mul'_map_apply_eq_dualDistribEquiv
    {F G : ConvolutionDual R B →ₗ[R] ConvolutionDual R A} {f g : A →ₗ[R] B}
    (hF : ∀ φ x, (F φ).ofConv x = φ.ofConv (f x))
    (hG : ∀ φ x, (G φ).ofConv x = φ.ofConv (g x))
    (w : ConvolutionDual R B ⊗[R] ConvolutionDual R B) (x : A) :
    (LinearMap.mul' R _ (TensorProduct.map F G w)).ofConv x =
      dualDistribEquiv R B w (TensorProduct.map f g (comul x)) := by
  induction w with
  | add u v hu hv => simp only [map_add, ofConv_add, LinearMap.add_apply, hu, hv]
  | tmul φ ψ =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, (ℛ R x).convMul_apply,
      hF, hG, ← (ℛ R x).eq, map_sum, dualDistribEquiv_tmul_apply]

variable {B : Type*} [Semiring B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]

/-- If `F` and `G` are transposes of `f` and `g`, then the convolution of `F` and `G`
is the transpose of the convolution of `f` and `g`, in the same order. -/
theorem ofConv_mul'_map_comul_apply
    {F G : ConvolutionDual R B →ₗ[R] ConvolutionDual R A} {f g : A →ₗ[R] B}
    (hF : ∀ φ x, (F φ).ofConv x = φ.ofConv (f x))
    (hG : ∀ φ x, (G φ).ofConv x = φ.ofConv (g x))
    (φ : ConvolutionDual R B) (x : A) :
    (LinearMap.mul' R _ (TensorProduct.map F G (comul φ))).ofConv x =
      φ.ofConv (LinearMap.mul' R _ (TensorProduct.map f g (comul x))) := by
  rw [ofConv_mul'_map_apply_eq_dualDistribEquiv hF hG, dualDistribEquiv_comul,
    LinearMap.comp_apply]

variable (k : Type u) (H : Type v) [CommSemiring k] [AddCommMonoid H] [Module k H]
  [CoalgebraStruct k H] [Module.Finite k H] [Module.Projective k H]

/-- The convolution product of two functionals, evaluated at `x`, is their tensor product evaluated
at the comultiplication of `x`. -/
theorem convMul_apply_eq_dualDistribEquiv (phi psi : ConvolutionDual k H) (x : H) :
    (phi * psi).ofConv x = dualDistribEquiv k H (phi ⊗ₜ[k] psi) (Coalgebra.comul x) := by
  simpa only [TensorProduct.map_id, LinearMap.id_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply] using
    ofConv_mul'_map_apply_eq_dualDistribEquiv (F := LinearMap.id) (G := LinearMap.id)
      (f := LinearMap.id) (g := LinearMap.id) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (phi ⊗ₜ[k] psi) x

end Convolution

section Bialgebra

open _root_.Coalgebra WithConv
open scoped _root_.Coalgebra

/-- Multiplicativity of the coproduct passes to the finite dual, even if multiplication
does not preserve the counit. The tensor calculation follows `Bialgebra.mulCoalgHom`. -/
theorem comul_convMul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] [Module.Finite R A] [Module.Projective R A]
    (h : ∀ a b : A, comul (R := R) (a * b) = comul a * comul b)
    (f g : ConvolutionDual R A) :
    comul (R := R) (f * g) = comul f * comul g := by
  -- Multiplication intertwines coproducts but need not preserve the counit.
  have hm : TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R A) ∘ₗ comul =
      comul ∘ₗ LinearMap.mul' R A := by
    refine TensorProduct.ext' fun a b ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.comul_tmul,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq, LinearMap.mul'_apply, h]
    simpa only [LinearMap.comp_apply, LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap] using
      (LinearMap.congr_fun LinearMap.mul'_tensor (comul a ⊗ₜ[R] comul b)).symm
  apply (WithConv.mulTensorEquiv R A A).injective
  calc
    _ = mulTensorEquiv R A A (comul f) * mulTensorEquiv R A A (comul g) := by
      simp only [mulTensorEquiv_comul, LinearMap.convMul_def, TensorProduct.map_comp,
        LinearMap.comp_assoc, hm]
    -- The pure-tensor rule needs only the coproduct data on `A`.
    _ = _ := by
      let : NonUnitalNonAssocSemiring (ConvolutionDual R A ⊗[R] ConvolutionDual R A) :=
        Algebra.TensorProduct.instNonUnitalNonAssocSemiring
      simp [← (ℛ R f).eq, ← (ℛ R g).eq, Finset.sum_mul, Finset.mul_sum]

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [Bialgebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The bialgebra structure on the finite dual. Multiplication is convolution and the coalgebra
operations are transposes of multiplication and unit on the original bialgebra. -/
noncomputable instance instBialgebra : Bialgebra k (ConvolutionDual k H) :=
  Bialgebra.mk' k (ConvolutionDual k H)
    (by
      rw [counit_apply]
      rw [LinearMap.convOne_apply, Bialgebra.counit_one, map_one])
    (fun {phi psi} ↦ by
      rw [counit_apply, counit_apply, counit_apply, LinearMap.convMul_apply,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
        LinearMap.mul'_apply])
    (by
      apply (dualDistribEquiv k H).injective
      apply TensorProduct.ext'
      intro x y
      simp [Algebra.TensorProduct.one_def])
    (fun {phi psi} ↦ comul_convMul Bialgebra.comul_mul phi psi)

end Bialgebra

end ConvolutionDual

namespace ConvolutionDual

variable (k : Type u) (H : Type v) [CommSemiring k] [CommSemiring H] [Algebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The coalgebra underlying the finite dual is cocommutative. -/
noncomputable instance instIsCocomm : Coalgebra.IsCocomm k (ConvolutionDual k H) where
  comm_comp_comul := by
    ext phi
    apply (dualDistribEquiv k H).injective
    apply TensorProduct.ext'
    intro x y
    simp [dualDistribEquiv_comm_apply, mul_comm]

end ConvolutionDual

namespace ConvolutionDual

section HopfAlgebraStruct

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [HopfAlgebraStruct k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The antipode operation on the finite dual, obtained by transposing the antipode of the
original Hopf algebra. -/
noncomputable instance instHopfAlgebraStruct :
    HopfAlgebraStruct k (ConvolutionDual k H) where
  antipode := (WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipode k (A := H)).dualMap ∘ₗ
        (WithConv.linearEquiv k _).toLinearMap

/-- The finite-dual antipode acts by precomposition with the original antipode. -/
@[simp, grind =]
theorem antipode_apply (phi : ConvolutionDual k H) (x : H) :
    (HopfAlgebra.antipode k (A := ConvolutionDual k H) phi).ofConv x =
      phi.ofConv (HopfAlgebra.antipode k x) := by
  simp [HopfAlgebraStruct.antipode]

end HopfAlgebraStruct

section HopfAlgebra

variable (k : Type u) (H : Type v) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [Module.Finite k H] [Module.Projective k H]

/-- The Hopf algebra structure on the finite dual. Its antipode is precomposition with the
antipode of the original finite projective Hopf algebra. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (ConvolutionDual k H) :=
  HopfAlgebra.ofConvInverse
    (HopfAlgebra.antipode k (A := ConvolutionDual k H))
    (by
      apply WithConv.ofConv_injective
      ext phi x
      rw [LinearMap.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
        ofConv_mul'_map_comul_apply (g := LinearMap.id) (antipode_apply k H) (fun _ _ ↦ rfl)]
      rw [← LinearMap.rTensor_def, HopfAlgebra.mul_antipode_rTensor_comul_apply]
      rw [LinearMap.convOne_apply, counit_apply, LinearMap.convAlgebraMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul]
      simp only [smul_eq_mul, Algebra.algebraMap_self_apply]
      rw [mul_comm])
    (by
      apply WithConv.ofConv_injective
      ext phi x
      rw [LinearMap.convMul_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
        ofConv_mul'_map_comul_apply (f := LinearMap.id) (fun _ _ ↦ rfl) (antipode_apply k H)]
      rw [← LinearMap.lTensor_def, HopfAlgebra.mul_antipode_lTensor_comul_apply]
      rw [LinearMap.convOne_apply, counit_apply, LinearMap.convAlgebraMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul]
      simp only [smul_eq_mul, Algebra.algebraMap_self_apply]
      rw [mul_comm])

end HopfAlgebra

end ConvolutionDual

end TauCeti
