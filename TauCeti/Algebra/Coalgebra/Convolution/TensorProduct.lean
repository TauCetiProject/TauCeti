/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# Convolution of bilinear forms on a tensor product of coalgebras

For coalgebras `A` and `B` over `R` and an `R`-algebra `C`, a bilinear form `P : A × B → R`
gives the element `a ⊗ b ↦ P(a, b)` of the convolution algebra of linear maps `A ⊗ B → C`. The
convolution product of two such elements is `a ⊗ b ↦ Σ P(a₁, b₁) Q(a₂, b₂)`
(`LinearMap.convMul_toConv_lift_apply_tmul`).

When `A` is finite and projective, every form on `A ⊗ B` is a sum of products `f ⊗ g` of
functionals, and the dual of `A ⊗ B` is the tensor product of the duals of `A` and `B`
(`WithConv.mulTensorEquiv`).
-/

public section

open scoped TensorProduct
open Coalgebra WithConv

variable {R A B C : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [AddCommMonoid B] [Module R B] [CoalgebraStruct R B] in
/-- The convolution of two linear maps on a tensor product evaluates on a pure tensor by
summing over the coproducts of its two factors. -/
theorem WithConv.convMul_apply_tmul
    [NonUnitalNonAssocSemiring C] [Module R C] [SMulCommClass R C C] [IsScalarTower R C C]
    (f g : WithConv (A ⊗[R] B →ₗ[R] C)) {a : A} {b : B}
    {ι κ : Type*} (ra : Repr R a ι) (rb : Repr R b κ) :
    (f * g).ofConv (a ⊗ₜ[R] b) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        f.ofConv (ra.left i ⊗ₜ[R] rb.left j) * g.ofConv (ra.right i ⊗ₜ[R] rb.right j) := by
  rw [LinearMap.convMul_apply, TensorProduct.comul_tmul, ← ra.eq, ← rb.eq]
  simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  exact Finset.sum_comm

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
  rw [WithConv.convMul_apply_tmul _ _ ra rb]
  simp only [comp_apply, TensorProduct.lift.tmul, Algebra.linearMap_apply, map_sum,
    map_mul]

end LinearMap

namespace WithConv

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

/-- The exterior product of two functionals is their image under `TensorProduct.dualDistrib`. -/
theorem ofConv_mulTensor (f : WithConv (Module.Dual R A)) (g : WithConv (Module.Dual R B)) :
    (mulTensor f g).ofConv = TensorProduct.dualDistrib R A B (f.ofConv ⊗ₜ g.ofConv) :=
  TensorProduct.ext' fun a b ↦ by simp

section Coalgebra

variable [Coalgebra R A] [Coalgebra R B] {C : Type*} [Semiring C] [Algebra R C]

/-- Pulling back two maps along the opposite tensor factors and multiplying by convolution
evaluates on a pure tensor as their values in reverse order. -/
@[simp↓] -- Evaluate before expanding the convolution or simplifying the product of the pullbacks.
theorem mulTensor_one_left_mul_mulTensor_one_right_apply_tmul
    (f : WithConv (A →ₗ[R] C)) (g : WithConv (B →ₗ[R] C)) (a : A) (b : B) :
    (mulTensor 1 g * mulTensor f 1).ofConv (a ⊗ₜ[R] b) = g.ofConv b * f.ofConv a := by
  let ra := ℛ R a
  let rb := ℛ R b
  have ha := sum_counit_smul ra
  have hb := sum_smul_counit rb
  rw [convMul_apply_tmul _ _ ra rb, Finset.sum_comm]
  simp only [mulTensor_apply_tmul, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  simpa only [map_sum, map_smul, Finset.sum_mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul, mul_comm] using congrArg₂ (fun x y => g.ofConv x * f.ofConv y) hb ha

end Coalgebra

variable [Module.Finite R A] [Module.Projective R A]

variable (R A B) in
/-- For modules `A` and `B` with `A` finite projective, the exterior product
`f ⊗ g ↦ mulTensor f g` of functionals identifies the tensor product of the duals of `A` and `B`
with the dual of `A ⊗ B`.
For coalgebras it is multiplicative for the convolution products (`mulTensorEquiv_mul`). -/
noncomputable def mulTensorEquiv :
    WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R B) ≃ₗ[R]
      WithConv (Module.Dual R (A ⊗[R] B)) :=
  TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R A))
      (WithConv.linearEquiv R (Module.Dual R B)) ≪≫ₗ
    .ofBijective _ TensorProduct.dualDistrib_bijective_of_finite_projective_left ≪≫ₗ
    (WithConv.linearEquiv R (Module.Dual R (A ⊗[R] B))).symm

/-- The comparison of duals sends a pure tensor to the exterior product. -/
@[simp]
theorem mulTensorEquiv_tmul (f : WithConv (Module.Dual R A)) (g : WithConv (Module.Dual R B)) :
    mulTensorEquiv R A B (f ⊗ₜ g) = mulTensor f g :=
  ofConv_injective (by simp [mulTensorEquiv, ofConv_mulTensor])

/-- The inverse comparison of duals recovers the factors of an exterior product. -/
@[simp]
theorem mulTensorEquiv_symm_mulTensor (f : WithConv (Module.Dual R A))
    (g : WithConv (Module.Dual R B)) : (mulTensorEquiv R A B).symm (mulTensor f g) = f ⊗ₜ g := by
  rw [← mulTensorEquiv_tmul, LinearEquiv.symm_apply_apply]

section Coalgebra

variable {A B : Type*} [AddCommMonoid A] [Module R A] [Coalgebra R A] [Module.Finite R A]
  [Module.Projective R A] [AddCommMonoid B] [Module R B] [Coalgebra R B]

/-- For coalgebras `A` and `B`, the comparison of duals is the algebra map `mulTensorAlgHom`. -/
theorem mulTensorEquiv_eq_mulTensorAlgHom
    (x : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R B)) :
    mulTensorEquiv R A B x = mulTensorAlgHom x := by
  induction x with
  | tmul f g => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Coalgebra

variable [CoalgebraStruct R A] [CoalgebraStruct R B] in
/-- The comparison of duals preserves convolution products for arbitrary coproducts
on `A` and `B`. -/
@[simp]
theorem mulTensorEquiv_mul (s t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R B)) :
    mulTensorEquiv R A B (s * t) = mulTensorEquiv R A B s * mulTensorEquiv R A B t := by
  let : NonUnitalNonAssocSemiring (WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R B)) :=
    Algebra.TensorProduct.instNonUnitalNonAssocSemiring
  induction s with
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul f g =>
    induction t with
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul h k => simp

end WithConv
