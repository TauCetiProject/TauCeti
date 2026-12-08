/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Scalar extension of the convolution dual

For a finite projective coalgebra `H` over a commutative semiring `k` and any commutative
`k`-algebra `K`, scalar extension identifies the convolution algebras
`K ⊗[k] ConvolutionDual k H` and `ConvolutionDual K (K ⊗[k] H)`.
The comparison sends `a ⊗ φ` to the functional taking `b ⊗ x` to
`a * b * algebraMap k K (φ x)`, and is natural in coalgebra homomorphisms.

In particular, the result applies to fixed-degree coordinate coalgebras, which need not carry
an algebra structure. This is the dualization step in scalar extension of Schur algebras.
The bialgebra comparison is constructed from this algebra comparison in
`TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Basic`.

The underlying linear equivalence is `TauCeti.Module.Dual.baseChangeEvaluationEquiv`.
The convolution argument extends the finite-bialgebra construction to coalgebras.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.
* J. A. Green, *Polynomial Representations of GLₙ*, §2.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConvolutionDual

universe u v w x

variable {k : Type u} {K : Type v} {H : Type w}
variable [CommSemiring k] [CommSemiring K] [Algebra k K]
variable [AddCommMonoid H] [Module k H] [Coalgebra k H]
variable [Module.Finite k H] [Module.Projective k H]

/-- The scalar-extended evaluation map as a linear equivalence. -/
private noncomputable def baseChangeLinearEquiv :
    K ⊗[k] ConvolutionDual k H ≃ₗ[K] ConvolutionDual K (K ⊗[k] H) :=
  ((WithConv.linearEquiv k _).baseChange k K).trans <|
    (Module.Dual.baseChangeEvaluationEquiv (R := k) (A := K) (M := H)).trans <|
      (WithConv.linearEquiv K _).symm

omit [Coalgebra k H] in
@[simp]
private theorem baseChangeLinearEquiv_tmul_apply_tmul
    (a b : K) (φ : ConvolutionDual k H) (x : H) :
    (baseChangeLinearEquiv (k := k) (K := K) (H := H) (a ⊗ₜ[k] φ)).ofConv
        (b ⊗ₜ[k] x) = a * b * algebraMap k K (φ.ofConv x) :=
  by simp [baseChangeLinearEquiv]

private theorem baseChangeLinearEquiv_one :
    baseChangeLinearEquiv (k := k) (K := K) (H := H)
      (1 ⊗ₜ[k] (1 : ConvolutionDual k H)) = 1 := by
  apply WithConv.ext
  ext x
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.restrictScalars_apply]
  rw [baseChangeLinearEquiv_tmul_apply_tmul]
  simp only [LinearMap.convOne_apply, TensorProduct.counit_tmul,
    CommSemiring.counit_apply, Algebra.algebraMap_self_apply, Algebra.smul_def, mul_one, one_mul]

private theorem baseChangeLinearEquiv_mul (a b : K) (φ ψ : ConvolutionDual k H) :
    baseChangeLinearEquiv (k := k) (K := K) (H := H)
        ((a * b) ⊗ₜ[k] (φ * ψ)) =
      baseChangeLinearEquiv (k := k) (K := K) (H := H) (a ⊗ₜ[k] φ) *
        baseChangeLinearEquiv (k := k) (K := K) (H := H) (b ⊗ₜ[k] ψ) := by
  apply WithConv.ext
  ext x
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.restrictScalars_apply]
  rw [baseChangeLinearEquiv_tmul_apply_tmul]
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  simp only [TensorProduct.comul_tmul, CommSemiring.comul_apply]
  generalize Coalgebra.comul (R := k) (A := H) x = q
  induction q using TensorProduct.inductionOn with
  | add q r hq hr =>
      simp only [map_add, hq, hr, mul_add, TensorProduct.tmul_add]
  | tmul y z =>
      simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply,
        baseChangeLinearEquiv_tmul_apply_tmul, map_mul]
      ring

/-- Convolution dualization commutes with extension of scalars for finite projective
coalgebras. No multiplication on the coalgebra or flatness of the scalar extension is needed. -/
noncomputable def baseChangeAlgEquiv (k : Type u) (K : Type v) (H : Type w)
    [CommSemiring k] [CommSemiring K] [Algebra k K]
    [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [Module.Finite k H] [Module.Projective k H] :
    K ⊗[k] ConvolutionDual k H ≃ₐ[K] ConvolutionDual K (K ⊗[k] H) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (baseChangeLinearEquiv (k := k) (K := K) (H := H))
    baseChangeLinearEquiv_mul baseChangeLinearEquiv_one

private theorem baseChangeAlgEquiv_apply (z : K ⊗[k] ConvolutionDual k H) :
    baseChangeAlgEquiv k K H z =
      baseChangeLinearEquiv (k := k) (K := K) (H := H) z := by
  rw [baseChangeAlgEquiv,
    Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply]

/-- On pure tensors the dual comparison is the scalar-extended evaluation pairing. -/
@[simp, grind =]
theorem baseChangeAlgEquiv_tmul_apply_tmul
    (a b : K) (φ : ConvolutionDual k H) (x : H) :
    (baseChangeAlgEquiv k K H (a ⊗ₜ[k] φ)).ofConv
        (b ⊗ₜ[k] x) = a * b * algebraMap k K (φ.ofConv x) := by
  rw [baseChangeAlgEquiv_apply]
  exact baseChangeLinearEquiv_tmul_apply_tmul a b φ x

/-- Scalar extension of convolution duals is natural contravariantly in finite projective
coalgebras. -/
theorem _root_.CoalgHom.convPrecomp_comp_baseChangeAlgEquiv
    {H' : Type x} [AddCommMonoid H'] [Module k H']
    [Coalgebra k H'] [Module.Finite k H'] [Module.Projective k H'] (f : H →ₗc[k] H') :
    (Coalgebra.TensorProduct.map (CoalgHom.id K K) f).convPrecomp.comp
        (baseChangeAlgEquiv k K H').toAlgHom =
      (baseChangeAlgEquiv k K H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K K) f.convPrecomp) := by
  ext z x
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
      simpa only [map_add, WithConv.ofConv_add,
        TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
        LinearMap.restrictScalars_apply, LinearMap.add_apply] using
        congrArg₂ (fun a b => a + b) hz hw
  | tmul a φ => simp

end TauCeti.ConvolutionDual
