/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# Transposition of convolution

Linear maps from a module with comultiplication to a finite projective algebra and their
transposes give the same scalar when convolved and paired. This allows convolution
identities such as the weak antipode laws to pass to the dual.
-/

public section

open Coalgebra TensorProduct WithConv
open scoped Coalgebra
open LinearMap (tensorComponent)

namespace TauCeti.ConvolutionDual

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [Semiring B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]

/-- Pairing an iterated coproduct with three functionals evaluates their convolution. -/
theorem pair_comul (f g h : ConvolutionDual R A) (x : A) :
    (f.ofConv ∘ₗ tensorComponent g.ofConv ∘ₗ (tensorComponent h.ofConv).lTensor A)
      (comul.lTensor A (comul (R := R) x)) = (f * (g * h)).ofConv x := by
  simp only [LinearMap.comp_apply, LinearMap.tensorComponent_lTensor_comul,
    LinearMap.convMul_eq_comp_tensorComponent f]

/-- If `F` and `G` are transposes of `f` and `g`, then the convolution of `F` and `G`
is the transpose of the convolution of `f` and `g`, in the same order. -/
theorem ofConv_mul'_map_comul_apply
    {F G : ConvolutionDual R B →ₗ[R] ConvolutionDual R A} {f g : A →ₗ[R] B}
    (hF : ∀ φ x, (F φ).ofConv x = φ.ofConv (f x))
    (hG : ∀ φ x, (G φ).ofConv x = φ.ofConv (g x))
    (φ : ConvolutionDual R B) (x : A) :
    (LinearMap.mul' R _ (TensorProduct.map F G (comul φ))).ofConv x =
      φ.ofConv (LinearMap.mul' R _ (TensorProduct.map f g (comul x))) := by
  have h (a b : B) :
      ∑ i ∈ (ℛ R φ).index, ((ℛ R φ).left i).ofConv a * ((ℛ R φ).right i).ofConv b =
        φ.ofConv (a * b) := by
    rw [← dualDistribEquiv_comul_apply, ← (ℛ R φ).eq]
    simp
  simp only [← (ℛ R φ).eq, ← (ℛ R x).eq, map_sum, ofConv_sum, LinearMap.sum_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, (ℛ R x).convMul_apply, hF, hG]
  rw [Finset.sum_comm]
  simp only [h]

end TauCeti.ConvolutionDual
