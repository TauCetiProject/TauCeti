/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# Representations of coproducts

Coassociativity `Σ (b₁)₁ ⊗ (b₁)₂ ⊗ b₂ = Σ b₁ ⊗ (b₂)₁ ⊗ (b₂)₂`, for finite representations of the
coproducts, evaluated by two linear functionals and a linear map to a module.

* `Coalgebra.Repr.sum_smul_right_eq`, `Coalgebra.Repr.sum_smul_middle_eq`,
  `Coalgebra.Repr.sum_smul_left_eq`: the linear map is applied to the right, middle or left leg.
* `Coalgebra.Repr.tensorRepr` represents the coproduct of a pure tensor from representations
  of the two coproducts. It works for coalgebras without multiplication. Mathlib's
  `Coalgebra.Repr.tmul` treats the bialgebra case.
-/

public section

open scoped TensorProduct

namespace Coalgebra.Repr

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Coalgebra R M] {b : M}
  {ι : Type*} (r : Repr R b ι) {κ Λ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i))
  (t : ∀ i, Repr R (r.right i) (Λ i)) {N : Type*} [AddCommMonoid N] [Module R N]
  (p q : M →ₗ[R] R) (H : M →ₗ[R] N)

/-- `Σ p(b₁) q(b₂) H(b₃)`, with the coproduct split on the left and on the right. -/
theorem sum_smul_right_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).left j) * q ((s i).right j)) • H (r.right i) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p (r.left i) * q ((t i).left j)) • H ((t i).right j) := by
  simpa [map_sum, smul_smul, mul_comm] using congrArg (TensorProduct.lift (LinearMap.lsmul R N) ∘ₗ
    _root_.TensorProduct.map p (TensorProduct.lift (LinearMap.lsmul R N) ∘ₗ
      _root_.TensorProduct.map q H))
      (sum_tmul_tmul_eq r s t)

/-- `Σ p(b₁) q(b₃) H(b₂)`, with the coproduct split on the left and on the right. -/
theorem sum_smul_middle_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).left j) * q (r.right i)) • H ((s i).right j) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p (r.left i) * q ((t i).right j)) • H ((t i).left j) := by
  simpa [map_sum, smul_smul, mul_comm] using congrArg (TensorProduct.lift (LinearMap.lsmul R N) ∘ₗ
    _root_.TensorProduct.map p (TensorProduct.lift (LinearMap.lsmul R N).flip ∘ₗ
      _root_.TensorProduct.map H q))
      (sum_tmul_tmul_eq r s t)

/-- `Σ p(b₂) q(b₃) H(b₁)`, with the coproduct split on the left and on the right. -/
theorem sum_smul_left_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).right j) * q (r.right i)) • H ((s i).left j) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p ((t i).left j) * q ((t i).right j)) • H (r.left i) := by
  simpa [map_sum] using congrArg (TensorProduct.lift (LinearMap.lsmul R N).flip ∘ₗ
    _root_.TensorProduct.map H (TensorProduct.lift (LinearMap.lsmul R R) ∘ₗ
      _root_.TensorProduct.map p q))
      (sum_tmul_tmul_eq r s t)

variable {C D : Type*} [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]

-- The nested representation in TensorProduct.map_convConj needs the right leg in its dependent
-- type. Projection rewrite lemmas alone leave a transport in the second representation.
/-- Tensor two coproduct representations without assuming a multiplication on either factor. -/
@[expose] def tensorRepr {c : C} {d : D} {ι κ : Type*} (r : Repr R c ι) (s : Repr R d κ) :
    Repr R (c ⊗ₜ[R] d) (ι × κ) where
  index := r.index ×ˢ s.index
  left p := r.left p.1 ⊗ₜ s.left p.2
  right p := r.right p.1 ⊗ₜ s.right p.2
  eq := by
    simp [← r.eq, ← s.eq, TensorProduct.sum_tmul r.index, TensorProduct.tmul_sum,
      ← Finset.sum_product']

variable {c : C} {d : D} {α β : Type*} (rr : Repr R c α) (ss : Repr R d β)

@[simp]
theorem tensorRepr_index : (tensorRepr rr ss).index = rr.index ×ˢ ss.index := (rfl)

@[simp]
theorem tensorRepr_left (i : α × β) :
    (tensorRepr rr ss).left i = rr.left i.1 ⊗ₜ ss.left i.2 := (rfl)

@[simp]
theorem tensorRepr_right (i : α × β) :
    (tensorRepr rr ss).right i = rr.right i.1 ⊗ₜ ss.right i.2 := (rfl)

end Coalgebra.Repr
