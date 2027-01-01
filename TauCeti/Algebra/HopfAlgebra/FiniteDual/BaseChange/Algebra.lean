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

For a coalgebra `H` over a commutative semiring `k` and any commutative `k`-algebra `K`, scalar
extension of linear functionals is a morphism of algebras
`TauCeti.ConvolutionDual.baseChangeAlgHom` from `K ⊗[k] ConvolutionDual k H` to
`ConvolutionDual K (K ⊗[k] H)`. It sends `a ⊗ φ` to the functional taking `b ⊗ x` to
`a * b * algebraMap k K (φ x)`, and is natural in coalgebra homomorphisms. No finiteness is
needed for this map, so it also applies to functionals on infinite-dimensional coordinate rings,
such as the distributions of an affine group scheme.

For a finite projective coalgebra the map is an equivalence,
`TauCeti.ConvolutionDual.baseChangeAlgEquiv`. In particular, the result applies to fixed-degree
coordinate coalgebras, which need not carry an algebra structure. This is the dualization step in
scalar extension of Schur algebras.
The bialgebra comparison is constructed from this algebra comparison in
`TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Basic`.

The underlying linear map is `TauCeti.Module.Dual.baseChangeEvaluation`, and the underlying linear
equivalence is `TauCeti.Module.Dual.baseChangeEvaluationEquiv`.

## Main declarations

* `TauCeti.ConvolutionDual.baseChangeAlgHom`: scalar extension of functionals on a coalgebra, as a
  morphism of algebras, with `CoalgHom.convPrecomp_comp_baseChangeAlgHom` for its naturality.
* `TauCeti.ConvolutionDual.baseChangeLinearEquiv`: the linear equivalence for a finite projective
  module, without a coalgebra structure.
* `TauCeti.ConvolutionDual.baseChangeAlgEquiv`: the equivalence for a finite projective
  coalgebra, with `CoalgHom.convPrecomp_comp_baseChangeAlgEquiv` for its naturality.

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

/-! ### Scalar extension of functionals as a morphism of algebras -/

/-- The scalar-extended evaluation map between the convolution duals, as a linear map. -/
private noncomputable def baseChangeLinearMap :
    K ⊗[k] ConvolutionDual k H →ₗ[K] ConvolutionDual K (K ⊗[k] H) :=
  (WithConv.linearEquiv K _).symm.toLinearMap ∘ₗ
    Module.Dual.baseChangeEvaluation (R := k) (A := K) (M := H) ∘ₗ
      (WithConv.linearEquiv k _).toLinearMap.baseChange K

omit [Coalgebra k H] in
@[simp]
private theorem baseChangeLinearMap_tmul_apply_tmul
    (a b : K) (φ : ConvolutionDual k H) (x : H) :
    (baseChangeLinearMap (k := k) (K := K) (H := H) (a ⊗ₜ[k] φ)).ofConv
        (b ⊗ₜ[k] x) = a * b * algebraMap k K (φ.ofConv x) :=
  by simp [baseChangeLinearMap]

private theorem baseChangeLinearMap_one :
    baseChangeLinearMap (k := k) (K := K) (H := H)
      (1 ⊗ₜ[k] (1 : ConvolutionDual k H)) = 1 := by
  apply WithConv.ext
  refine TensorProduct.AlgebraTensorModule.ext fun c x => ?_
  rw [baseChangeLinearMap_tmul_apply_tmul]
  simp [Algebra.smul_def, mul_comm]

private theorem baseChangeLinearMap_mul (a b : K) (φ ψ : ConvolutionDual k H) :
    baseChangeLinearMap (k := k) (K := K) (H := H)
        ((a * b) ⊗ₜ[k] (φ * ψ)) =
      baseChangeLinearMap (k := k) (K := K) (H := H) (a ⊗ₜ[k] φ) *
        baseChangeLinearMap (k := k) (K := K) (H := H) (b ⊗ₜ[k] ψ) := by
  apply WithConv.ext
  refine TensorProduct.AlgebraTensorModule.ext fun c x => ?_
  rw [baseChangeLinearMap_tmul_apply_tmul]
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  simp only [TensorProduct.comul_tmul, CommSemiring.comul_apply]
  generalize Coalgebra.comul (R := k) (A := H) x = q
  induction q using TensorProduct.inductionOn with
  | add q r hq hr =>
      simp only [map_add, hq, hr, mul_add, TensorProduct.tmul_add]
  | tmul y z =>
      simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply,
        baseChangeLinearMap_tmul_apply_tmul, map_mul]
      ring

/-- Scalar extension of linear functionals on a coalgebra, as a morphism from the scalar
extension of the convolution dual to the convolution dual of the scalar extension. It sends
`a ⊗ φ` to the functional taking `b ⊗ x` to `a * b * algebraMap k K (φ x)`.

No finiteness of the coalgebra is assumed; for a finite projective coalgebra it is the
equivalence `TauCeti.ConvolutionDual.baseChangeAlgEquiv`. -/
noncomputable def baseChangeAlgHom (k : Type u) (K : Type v) (H : Type w)
    [CommSemiring k] [CommSemiring K] [Algebra k K]
    [AddCommMonoid H] [Module k H] [Coalgebra k H] :
    K ⊗[k] ConvolutionDual k H →ₐ[K] ConvolutionDual K (K ⊗[k] H) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (baseChangeLinearMap (k := k) (K := K) (H := H))
    baseChangeLinearMap_mul baseChangeLinearMap_one

/-- On pure tensors, scalar extension of functionals is the scalar-extended evaluation
pairing. -/
@[simp, grind =]
theorem baseChangeAlgHom_tmul_apply_tmul
    (a b : K) (φ : ConvolutionDual k H) (x : H) :
    (baseChangeAlgHom k K H (a ⊗ₜ[k] φ)).ofConv
        (b ⊗ₜ[k] x) = a * b * algebraMap k K (φ.ofConv x) := by
  rw [baseChangeAlgHom, Algebra.TensorProduct.algHomOfLinearMapTensorProduct_apply]
  exact baseChangeLinearMap_tmul_apply_tmul a b φ x

/-- Scalar extension of functionals is natural contravariantly in the coalgebra. -/
theorem _root_.CoalgHom.convPrecomp_comp_baseChangeAlgHom
    {H' : Type x} [AddCommMonoid H'] [Module k H'] [Coalgebra k H'] (f : H →ₗc[k] H') :
    (Coalgebra.TensorProduct.map (CoalgHom.id K K) f).convPrecomp.comp
        (baseChangeAlgHom k K H') =
      (baseChangeAlgHom k K H).comp
        (Algebra.TensorProduct.map (AlgHom.id K K) f.convPrecomp) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a φ =>
      apply WithConv.ext
      refine TensorProduct.AlgebraTensorModule.ext fun b x => ?_
      simp

/-! ### The equivalence for a finite projective coalgebra -/

variable [Module.Finite k H] [Module.Projective k H]

/-- Dualization commutes with extension of scalars for a finite projective module `H`, as a linear
equivalence of convolution duals. It needs no coalgebra structure on `H`; if `H` is a coalgebra,
then it is multiplicative, see `TauCeti.ConvolutionDual.baseChangeAlgEquiv`. -/
noncomputable def baseChangeLinearEquiv (k : Type u) (K : Type v) (H : Type w)
    [CommSemiring k] [CommSemiring K] [Algebra k K]
    [AddCommMonoid H] [Module k H] [Module.Finite k H] [Module.Projective k H] :
    K ⊗[k] ConvolutionDual k H ≃ₗ[K] ConvolutionDual K (K ⊗[k] H) :=
  ((WithConv.linearEquiv k _).baseChange k K).trans <|
    (Module.Dual.baseChangeEvaluationEquiv (R := k) (A := K) (M := H)).trans <|
      (WithConv.linearEquiv K _).symm

omit [Coalgebra k H] in
private theorem baseChangeLinearEquiv_apply (z : K ⊗[k] ConvolutionDual k H) :
    baseChangeLinearEquiv k K H z = baseChangeLinearMap z := by
  rw [← LinearEquiv.coe_toLinearMap]
  simp only [baseChangeLinearEquiv, baseChangeLinearMap, LinearEquiv.coe_trans,
    LinearEquiv.coe_baseChange, Module.Dual.baseChangeEvaluationEquiv_toLinearMap,
    LinearMap.comp_assoc]

omit [Coalgebra k H] in
/-- On pure tensors, the linear equivalence is the scalar-extended evaluation pairing. -/
@[simp, grind =]
theorem baseChangeLinearEquiv_tmul_apply_tmul
    (a b : K) (φ : ConvolutionDual k H) (x : H) :
    (baseChangeLinearEquiv k K H (a ⊗ₜ[k] φ)).ofConv
        (b ⊗ₜ[k] x) = a * b * algebraMap k K (φ.ofConv x) := by
  rw [baseChangeLinearEquiv_apply, baseChangeLinearMap_tmul_apply_tmul]

/-- Convolution dualization commutes with extension of scalars for finite projective
coalgebras. No multiplication on the coalgebra or flatness of the scalar extension is needed. -/
noncomputable def baseChangeAlgEquiv (k : Type u) (K : Type v) (H : Type w)
    [CommSemiring k] [CommSemiring K] [Algebra k K]
    [AddCommMonoid H] [Module k H] [Coalgebra k H]
    [Module.Finite k H] [Module.Projective k H] :
    K ⊗[k] ConvolutionDual k H ≃ₐ[K] ConvolutionDual K (K ⊗[k] H) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (baseChangeLinearEquiv k K H)
    (fun a b φ ψ ↦ by
      simp only [baseChangeLinearEquiv_apply]
      exact baseChangeLinearMap_mul a b φ ψ)
    (by
      rw [baseChangeLinearEquiv_apply]
      exact baseChangeLinearMap_one)

/-- The linear equivalence underlying `baseChangeAlgEquiv` is `baseChangeLinearEquiv`. -/
@[simp]
theorem baseChangeAlgEquiv_toLinearEquiv :
    AlgEquiv.toLinearEquiv (A₁ := K ⊗[k] ConvolutionDual k H)
      (A₂ := ConvolutionDual K (K ⊗[k] H)) (baseChangeAlgEquiv k K H) =
        baseChangeLinearEquiv k K H :=
  LinearEquiv.ext fun z ↦ by
    rw [AlgEquiv.toLinearEquiv_apply, baseChangeAlgEquiv,
      Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct_apply]

/-- The equivalence for a finite projective coalgebra acts by scalar extension of
functionals. -/
@[simp]
theorem baseChangeAlgEquiv_apply (z : K ⊗[k] ConvolutionDual k H) :
    baseChangeAlgEquiv k K H z = baseChangeAlgHom k K H z := by
  rw [← AlgEquiv.toLinearEquiv_apply (A₁ := K ⊗[k] ConvolutionDual k H)
    (A₂ := ConvolutionDual K (K ⊗[k] H)), baseChangeAlgEquiv_toLinearEquiv,
    baseChangeLinearEquiv_apply, baseChangeAlgHom,
    Algebra.TensorProduct.algHomOfLinearMapTensorProduct_apply]

/-- The morphism of algebras underlying `baseChangeAlgEquiv` is scalar extension of
functionals. -/
@[simp]
theorem baseChangeAlgEquiv_toAlgHom :
    (baseChangeAlgEquiv k K H).toAlgHom = baseChangeAlgHom k K H :=
  AlgHom.ext baseChangeAlgEquiv_apply

/-- On pure tensors the dual comparison is the scalar-extended evaluation pairing. -/
@[grind =]
theorem baseChangeAlgEquiv_tmul_apply_tmul
    (a b : K) (φ : ConvolutionDual k H) (x : H) :
    (baseChangeAlgEquiv k K H (a ⊗ₜ[k] φ)).ofConv
        (b ⊗ₜ[k] x) = a * b * algebraMap k K (φ.ofConv x) := by
  rw [baseChangeAlgEquiv_apply]
  exact baseChangeAlgHom_tmul_apply_tmul a b φ x

/-- Scalar extension of convolution duals is natural contravariantly in finite projective
coalgebras. -/
theorem _root_.CoalgHom.convPrecomp_comp_baseChangeAlgEquiv
    {H' : Type x} [AddCommMonoid H'] [Module k H']
    [Coalgebra k H'] [Module.Finite k H'] [Module.Projective k H'] (f : H →ₗc[k] H') :
    (Coalgebra.TensorProduct.map (CoalgHom.id K K) f).convPrecomp.comp
        (baseChangeAlgEquiv k K H').toAlgHom =
      (baseChangeAlgEquiv k K H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K K) f.convPrecomp) := by
  rw [baseChangeAlgEquiv_toAlgHom, baseChangeAlgEquiv_toAlgHom]
  exact f.convPrecomp_comp_baseChangeAlgHom

end TauCeti.ConvolutionDual
