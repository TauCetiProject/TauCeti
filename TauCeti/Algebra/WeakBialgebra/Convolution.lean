/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import TauCeti.Algebra.WeakBialgebra.Basic

/-!
# Convolution and weak bialgebra multiplication

Multiplication in a weak bialgebra preserves the coproduct and therefore pulls back
convolution products. This gives the convolution identities on the tensor square used
to prove that the antipode reverses multiplication.
-/

public section

open Coalgebra TensorProduct WithConv

namespace TauCeti.WeakBialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [WeakBialgebra R A]
  [Semiring B] [Algebra R B]

local notation "μ" => LinearMap.mul' R A

/-- Precomposition with multiplication in a weak bialgebra preserves convolution. -/
theorem toConv_comp_mul'_convMul (f g : WithConv (A →ₗ[R] B)) :
    toConv ((f * g).ofConv ∘ₗ μ) =
      toConv (f.ofConv ∘ₗ μ) * toConv (g.ofConv ∘ₗ μ) := by
  refine ofConv_injective (TensorProduct.ext' fun a b => ?_)
  rw [LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.convMul_apply, comul_mul,
    LinearMap.convMul_apply, TensorProduct.comul_tmul, ← (ℛ R a).eq, ← (ℛ R b).eq]
  simp only [Finset.sum_mul, Finset.mul_sum, sum_tmul, tmul_sum, map_sum,
    Algebra.TensorProduct.tmul_mul_tmul, AlgebraTensorModule.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mul'_apply]

end TauCeti.WeakBialgebra
