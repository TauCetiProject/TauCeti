/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Coassociativity in representations of coproducts

* `Coalgebra.sum_mul_mul_eq`: coassociativity in finite representations of the coproducts, evaluated
  by the product of three linear maps to an algebra.
-/

public section

open scoped TensorProduct

namespace Coalgebra

variable {R M C : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Coalgebra R M]
  [Semiring C] [Algebra R C]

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
