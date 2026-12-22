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

Coassociativity `Σ (b₁)₁ ⊗ (b₁)₂ ⊗ b₂ = Σ b₁ ⊗ (b₂)₁ ⊗ (b₂)₂`, for finite representations of the
coproducts, evaluated by three linear maps.

* `Coalgebra.Repr.sum_mul_mul_eq`: the product of three linear maps to an algebra, which need not be
  unital or associative.
* `Coalgebra.Repr.sum_smul_right_eq`, `Coalgebra.Repr.sum_smul_middle_eq`,
  `Coalgebra.Repr.sum_smul_left_eq`: two linear functionals and a linear map to a module, the linear
  map being applied to the right, middle or left leg.
-/

public section

open scoped TensorProduct

namespace Coalgebra.Repr

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Coalgebra R M] {b : M}
  {ι : Type*} (r : Repr R b ι) {κ Λ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i))
  (t : ∀ i, Repr R (r.right i) (Λ i))

/-- Coassociativity `Σ (b₁)₁ ⊗ (b₁)₂ ⊗ b₂ = Σ b₁ ⊗ (b₂)₁ ⊗ (b₂)₂`, evaluated by the product of three
linear maps to an algebra. -/
theorem sum_mul_mul_eq {C : Type*} [NonUnitalNonAssocSemiring C] [Module R C]
    [SMulCommClass R C C] [IsScalarTower R C C] (P Q H : M →ₗ[R] C) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, P ((s i).left j) * Q ((s i).right j) * H (r.right i) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, P (r.left i) * Q ((t i).left j) * H ((t i).right j) := by
  simpa [map_sum] using congrArg (LinearMap.mul' R C ∘ₗ
    TensorProduct.map (LinearMap.mul' R C ∘ₗ TensorProduct.map P Q) H ∘ₗ
      (TensorProduct.assoc R M M M).symm.toLinearMap) (sum_tmul_tmul_eq r s t)

variable {N : Type*} [AddCommMonoid N] [Module R N] (p q : M →ₗ[R] R) (H : M →ₗ[R] N)

/-- `Σ p(b₁) q(b₂) H(b₃)`, with the coproduct split on the left and on the right. -/
theorem sum_smul_right_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).left j) * q ((s i).right j)) • H (r.right i) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p (r.left i) * q ((t i).left j)) • H ((t i).right j) := by
  simpa [map_sum, smul_smul, mul_comm] using congrArg (TensorProduct.lift (LinearMap.lsmul R N) ∘ₗ
    TensorProduct.map p (TensorProduct.lift (LinearMap.lsmul R N) ∘ₗ TensorProduct.map q H))
      (sum_tmul_tmul_eq r s t)

/-- `Σ p(b₁) q(b₃) H(b₂)`, with the coproduct split on the left and on the right. -/
theorem sum_smul_middle_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).left j) * q (r.right i)) • H ((s i).right j) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p (r.left i) * q ((t i).right j)) • H ((t i).left j) := by
  simpa [map_sum, smul_smul, mul_comm] using congrArg (TensorProduct.lift (LinearMap.lsmul R N) ∘ₗ
    TensorProduct.map p (TensorProduct.lift (LinearMap.lsmul R N).flip ∘ₗ TensorProduct.map H q))
      (sum_tmul_tmul_eq r s t)

/-- `Σ p(b₂) q(b₃) H(b₁)`, with the coproduct split on the left and on the right. -/
theorem sum_smul_left_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).right j) * q (r.right i)) • H ((s i).left j) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p ((t i).left j) * q ((t i).right j)) • H (r.left i) := by
  simpa [map_sum] using congrArg (TensorProduct.lift (LinearMap.lsmul R N).flip ∘ₗ
    TensorProduct.map H (LinearMap.mul' R R ∘ₗ TensorProduct.map p q)) (sum_tmul_tmul_eq r s t)

end Coalgebra.Repr
