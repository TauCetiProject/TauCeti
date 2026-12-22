/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# Convolution of bilinear forms on a tensor product of coalgebras

For coalgebras `A` and `B` over `R` and an `R`-algebra `C`, a bilinear form `P : A × B → R`
gives the element `a ⊗ b ↦ P(a, b)` of the convolution algebra of linear maps `A ⊗ B → C`. The
convolution product of two such elements is `a ⊗ b ↦ Σ P(a₁, b₁) Q(a₂, b₂)`
(`LinearMap.convMul_toConv_lift_apply_tmul`).
-/

public section

open scoped TensorProduct
open Coalgebra WithConv

namespace LinearMap

variable {R A B C : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [AddCommMonoid B] [Module R B] [CoalgebraStruct R B] [Semiring C] [Algebra R C]

/-- The convolution product of the forms `a ⊗ b ↦ P(a, b)` and `a ⊗ b ↦ Q(a, b)` with values in
`C` is `a ⊗ b ↦ Σ P(a₁, b₁) Q(a₂, b₂)`, in any representations of `Δ a` and `Δ b`. -/
theorem convMul_toConv_lift_apply_tmul (P Q : A →ₗ[R] B →ₗ[R] R) {a : A} {b : B}
    {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    (toConv (Algebra.linearMap R C ∘ₗ TensorProduct.lift P) *
        toConv (Algebra.linearMap R C ∘ₗ TensorProduct.lift Q)) (a ⊗ₜ[R] b) =
      algebraMap R C (∑ i ∈ ra.index, ∑ j ∈ rb.index,
        P (ra.left i) (rb.left j) * Q (ra.right i) (rb.right j)) := by
  rw [convMul_apply, TensorProduct.comul_tmul, ← ra.eq, ← rb.eq]
  simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    coe_comp, Function.comp_apply, TensorProduct.lift.tmul, Algebra.linearMap_apply, mul'_apply,
    map_mul]
  exact Finset.sum_comm

end LinearMap
