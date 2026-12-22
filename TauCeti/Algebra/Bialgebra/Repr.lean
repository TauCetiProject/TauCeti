/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Representations of coproducts

Two complements to Mathlib's `Coalgebra.Repr`, the representations `Δ a = Σ a₁ ⊗ a₂` of a coproduct
as a finite sum of pure tensors.

## Main definitions and results

* `Coalgebra.Repr.one`: the representation `Δ 1 = 1 ⊗ 1` in a bialgebra.
* `Coalgebra.sum_mul_mul_eq`: coassociativity, evaluated by the product of three linear maps to an
  algebra.
-/

public section

open scoped TensorProduct

namespace Coalgebra

variable (R : Type*) [CommSemiring R]

/-- The representation `Δ 1 = 1 ⊗ 1` in a bialgebra. -/
@[expose, simps]
def Repr.one (A : Type*) [Semiring A] [Bialgebra R A] : Repr R (1 : A) Unit where
  index := {()}
  left _ := 1
  right _ := 1
  eq := by simp [Algebra.TensorProduct.one_def]

variable {R} {M C : Type*} [AddCommMonoid M] [Module R M] [Coalgebra R M] [Semiring C] [Algebra R C]

/-- Coassociativity `Σ (b₁)₁ ⊗ (b₁)₂ ⊗ b₂ = Σ b₁ ⊗ (b₂)₁ ⊗ (b₂)₂`, evaluated by the product of three
linear maps to an algebra. -/
theorem sum_mul_mul_eq (P Q H : M →ₗ[R] C) {b : M} {ι : Type*} (r : Repr R b ι)
    {κ Λ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i)) (t : ∀ i, Repr R (r.right i) (Λ i)) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, P ((s i).left j) * Q ((s i).right j) * H (r.right i) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, P (r.left i) * Q ((t i).left j) * H ((t i).right j) := by
  have h := congrArg (LinearMap.mul' R C ∘ₗ TensorProduct.map P (LinearMap.mul' R C ∘ₗ
    TensorProduct.map Q H)) (sum_tmul_tmul_eq r s t)
  simpa [map_sum, mul_assoc] using h

end Coalgebra
