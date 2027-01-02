/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Equivariance of tensor multiplication

The multiplication map `LinearMap.mul' R A : A ⊗[R] A → A` intertwines left multiplication on
the first tensor factor with left multiplication on `A`, and right multiplication on the second
tensor factor with right multiplication on `A`.  These identities show, for instance, that the
kernel of multiplication is stable under the outer bimodule actions.

The multiplication map `TauCeti.LinearMap.mulUnop' R A : A ⊗[R] Aᵐᵒᵖ → A`, `a ⊗ bᵒᵖ ↦ a b`,
is the variant with the second factor read in the opposite algebra. For a commutative `A` it is
the underlying linear map of the algebra homomorphism `Algebra.TensorProduct.lmulOp R A`, defined in
`TauCeti.RingTheory.TensorProduct.Enveloping`.

Right multiplication `LinearMap.mulRight R a` is additive and `R`-linear in `a`
(`TauCeti.LinearMap.mulRight_add`, `TauCeti.LinearMap.mulRight_smul`), and right multiplication by
`algebraMap R A r` is the action of `r` (`TauCeti.Algebra.mulRight_algebraMap`).

`TauCeti.Algebra.lsmul_eq_mulLeft` identifies the action `Algebra.lsmul R R A a` of `a` on `A`
itself with left multiplication `LinearMap.mulLeft R a`.

Left multiplication `Algebra.lmul R A` is the action map `Algebra.lsmul R R A` of `A` on itself
regarded as a module over itself (`TauCeti.Algebra.lmul_eq_lsmul`), so results about the trace or
action of an arbitrary module specialise to the regular module.

`LinearMap.mulLeft_sub_smul_mulRight_pow_apply` is the binomial expansion of the powers of the
twisted commutator `b ↦ a * b - v • (b * a)`, for any scalar `v`.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace LinearMap

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Multiplication `A ⊗ A → A` turns left multiplication on the first factor into left
multiplication. -/
theorem mul'_rTensor_mulLeft (a : A) (t : A ⊗[R] A) :
    LinearMap.mul' R A ((LinearMap.mulLeft R a).rTensor A t) =
      a * LinearMap.mul' R A t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- Multiplication `A ⊗ A → A` turns right multiplication on the second factor into right
multiplication. -/
theorem mul'_lTensor_mulRight (a : A) (t : A ⊗[R] A) :
    LinearMap.mul' R A ((LinearMap.mulRight R a).lTensor A t) =
      LinearMap.mul' R A t * a := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

omit [SMulCommClass R A A] in
/-- Right multiplication is additive in the multiplier. -/
theorem mulRight_add (a b : A) :
    LinearMap.mulRight R (a + b) = LinearMap.mulRight R a + LinearMap.mulRight R b := by
  ext
  simp [mul_add]

/-- Right multiplication is `R`-linear in the multiplier. -/
theorem mulRight_smul (r : R) (a : A) :
    LinearMap.mulRight R (r • a) = r • LinearMap.mulRight R a := by
  ext
  simp [mul_smul_comm]

variable (R A) in
/-- Multiplication `A ⊗ Aᵐᵒᵖ → A`, `a ⊗ bᵒᵖ ↦ a b`. -/
noncomputable def mulUnop' : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ
    TensorProduct.map LinearMap.id (MulOpposite.opLinearEquiv R).symm.toLinearMap

/-- `TauCeti.LinearMap.mulUnop'` on elementary tensors. -/
@[simp]
theorem mulUnop'_tmul (a : A) (b : Aᵐᵒᵖ) : mulUnop' R A (a ⊗ₜ b) = a * b.unop :=
  (rfl)

end LinearMap

namespace Algebra

/-- Left multiplication by `a` in an `R`-algebra, as `Algebra.lsmul`, is `LinearMap.mulLeft R a`.
This converts, for instance, a commutator with `Algebra.lsmul R R A a` into one with
`LinearMap.mulLeft R a`. -/
theorem lsmul_eq_mulLeft {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) : Algebra.lsmul R R A a = LinearMap.mulLeft R a :=
  LinearMap.ext fun x ↦ smul_eq_mul a x

/-- Right multiplication by a scalar `algebraMap R A r` is the scalar action of `r`. -/
theorem mulRight_algebraMap {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (r : R) :
    LinearMap.mulRight R (algebraMap R A r) = r • LinearMap.id := by
  ext
  simp [Algebra.commutes, Algebra.smul_def]

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Left multiplication `L_a` is the action of `a` on `A` regarded as a module over itself. -/
theorem lmul_eq_lsmul : Algebra.lmul R A = Algebra.lsmul R R A := by
  ext a z
  rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Algebra.lsmul_apply, smul_eq_mul]

/-- The algebra homomorphism `Algebra.lmul` sends an element to its left multiplication map. -/
theorem lmul_eq_mulLeft (a : A) : Algebra.lmul R A a = LinearMap.mulLeft R a := by
  rw [lmul_eq_lsmul, lsmul_eq_mulLeft]

end Algebra

end TauCeti

/-- **The iterated twisted commutator.** For a scalar `v`, the `n`-th power of the operator
`b ↦ a * b - v • (b * a)` sends `b` to the sum of the products `a ^ m * b * a ^ (n - m)` with the
coefficients `n.choose m * (-v) ^ (n - m)`. -/
theorem LinearMap.mulLeft_sub_smul_mulRight_pow_apply {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (v : R) (a b : A) (n : ℕ) :
    ((LinearMap.mulLeft R a - v • LinearMap.mulRight R a) ^ n) b =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : R) * (-v) ^ (n - m)) • (a ^ m * b * a ^ (n - m)) := by
  have hcomm : Commute (LinearMap.mulLeft R a) ((-v) • LinearMap.mulRight R a) :=
    (LinearMap.commute_mulLeft_right a a).smul_right _
  have hsub : LinearMap.mulLeft R a - v • LinearMap.mulRight R a =
      LinearMap.mulLeft R a + (-v) • LinearMap.mulRight R a := by
    ext x
    simp [sub_eq_add_neg]
  rw [hsub, hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Nat.cast_comm, ← nsmul_eq_mul]
  simp only [smul_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.smul_apply,
    mul_apply_eq_comp, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_smul_comm,
    mul_smul, Nat.cast_smul_eq_nsmul, mul_assoc]
