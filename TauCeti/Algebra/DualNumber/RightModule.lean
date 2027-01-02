/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.Opposite

/-!
# Right modules over the dual numbers

Let `R` be a commutative semiring. A right module over the dual numbers `R[ε] = R[ε]/ε²`, that is a
module over `R[ε]ᵐᵒᵖ`, is an `R`-module with an endomorphism of square zero, the action of `ε`.

## Main definitions

* `DualNumber.moduleOpOfSqZero`: the right `R[ε]`-module given by a square-zero endomorphism.
* `LinearMap.ofMapOpEpsSMul`: an `R`-linear map which commutes with the action of `ε`, as a map of
  right `R[ε]`-modules.

## Main results

* `DualNumber.op_smul_eq`: `x · a = a₀ x + a₁ (x · ε)` for `a = a₀ + a₁ ε`.
-/

public section

open DualNumber MulOpposite

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

section Action

variable [Module R[ε]ᵐᵒᵖ M] [IsScalarTower R R[ε]ᵐᵒᵖ M] [Module R[ε]ᵐᵒᵖ N]
  [IsScalarTower R R[ε]ᵐᵒᵖ N]

/-- A right action of the dual numbers is determined by the action of `ε`. -/
theorem DualNumber.op_smul_eq (a : R[ε]) (x : M) :
    op a • x = a.fst • x + a.snd • (op (ε : R[ε]) • x) := by
  have ha : a = a.fst • (1 : R[ε]) + a.snd • ε := by ext <;> simp
  conv_lhs => rw [ha]
  rw [op_add, op_smul, op_smul, add_smul, smul_assoc, smul_assoc, op_one, one_smul]

omit [Module R M] [IsScalarTower R R[ε]ᵐᵒᵖ M] in
/-- Acting twice by `ε` is zero. -/
@[simp]
theorem DualNumber.op_eps_smul_op_eps_smul (x : M) :
    op (ε : R[ε]) • op (ε : R[ε]) • x = 0 := by
  rw [smul_smul, ← op_mul, eps_mul_eps, op_zero]
  exact zero_smul R[ε]ᵐᵒᵖ x

/-- An `R`-linear map which commutes with the action of `ε` is a map of right modules over the dual
numbers. -/
def LinearMap.ofMapOpEpsSMul (f : M →ₗ[R] N)
    (hf : ∀ x, f (op (ε : R[ε]) • x) = op (ε : R[ε]) • f x) : M →ₗ[R[ε]ᵐᵒᵖ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    rw [← op_unop a, DualNumber.op_smul_eq a.unop x, map_add, map_smul, map_smul, hf,
      RingHom.id_apply, DualNumber.op_smul_eq a.unop (f x)]

@[simp]
theorem LinearMap.ofMapOpEpsSMul_apply (f : M →ₗ[R] N)
    (hf : ∀ x, f (op (ε : R[ε]) • x) = op (ε : R[ε]) • f x) (x : M) :
    f.ofMapOpEpsSMul hf x = f x :=
  (rfl)

end Action

/-- The right module over the dual numbers on an `R`-module `M` in which `ε` acts by a given
square-zero endomorphism. -/
@[instance_reducible]
def DualNumber.moduleOpOfSqZero (e : Module.End R M) (he : e * e = 0) : Module R[ε]ᵐᵒᵖ M :=
  Module.compHom M ((DualNumber.lift ⟨(Algebra.ofId R (Module.End R M), e), he,
    fun r ↦ (Algebra.commutes r e).symm⟩).toRingHom.comp
      (RingEquiv.toOpposite R[ε]).symm.toRingHom)

/-- The action of `DualNumber.moduleOpOfSqZero`. -/
theorem DualNumber.moduleOpOfSqZero_op_smul (e : Module.End R M) (he : e * e = 0) (a : R[ε])
    (x : M) : letI := moduleOpOfSqZero e he; op a • x = a.fst • x + a.snd • e x := by
  have h : DualNumber.lift ⟨(Algebra.ofId R (Module.End R M), e), he,
      fun r ↦ (Algebra.commutes r e).symm⟩ a = algebraMap R _ a.fst + algebraMap R _ a.snd * e := by
    simp [DualNumber.lift_apply_apply, Algebra.ofId_apply]
  -- The action of `moduleOpOfSqZero` is by definition evaluation of this endomorphism.
  exact (LinearMap.congr_fun h x).trans (by simp)
