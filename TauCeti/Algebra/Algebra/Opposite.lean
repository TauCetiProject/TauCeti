/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite

/-!
# Algebra homomorphisms and linear maps on opposite algebras

Package `AlgHom.toOpposite` when commutativity of the domain supplies its commutation hypothesis.

A linear endomorphism `d` of `A` induces the endomorphism `op ∘ d ∘ unop` of `Aᵐᵒᵖ`, its conjugate
by `MulOpposite.opLinearEquiv`. It vanishes at `b` exactly when `d` vanishes at `unop b`
(`LinearMap.conj_opLinearEquiv_apply_eq_zero_iff`), and `AlgEquiv.opOp` intertwines `d` with the
endomorphism induced on the double opposite (`LinearMap.conj_conj_opLinearEquiv_opOp`).
-/

public section

variable {K L A : Type*} [CommSemiring K] [CommSemiring L] [Semiring A] [Algebra K L]
  [Algebra K A]

/-- The opposite-valued algebra homomorphism induced by a map from commutative `L`. -/
def AlgHom.toOppositeOfComm (f : L →ₐ[K] A) : L →ₐ[K] Aᵐᵒᵖ :=
  f.toOpposite fun x y ↦ (Commute.all x y).map f

/-- The induced homomorphism sends `x` to the opposite of `f x`. -/
@[simp]
theorem AlgHom.toOppositeOfComm_apply (f : L →ₐ[K] A) (x : L) :
    f.toOppositeOfComm x = MulOpposite.op (f x) :=
  (rfl)

open MulOpposite

/-- The map `op ∘ d ∘ unop` induced by `d` on `Aᵐᵒᵖ` vanishes at `b` exactly when `d` vanishes at
`unop b`. For instance, elements of `Aᵐᵒᵖ` are cycles for the induced differential exactly when
their unopposed elements are cycles for `d`. -/
theorem LinearMap.conj_opLinearEquiv_apply_eq_zero_iff {R A : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] (d : A →ₗ[R] A) {b : Aᵐᵒᵖ} :
    (opLinearEquiv R).conj d b = 0 ↔ d (unop b) = 0 := by
  simp [LinearEquiv.conj_apply_apply]

/-- The differential `op ∘ (op ∘ d ∘ unop) ∘ unop` of `Aᵐᵒᵖᵐᵒᵖ` is `d` read through
`AlgEquiv.opOp`: a right module over the double opposite of `(A, d)` restricts along
`AlgEquiv.opOp` to a right module over `(A, d)`. -/
theorem LinearMap.conj_conj_opLinearEquiv_opOp {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (d : A →ₗ[R] A) (a : A) :
    (opLinearEquiv R).conj ((opLinearEquiv R).conj d) ((AlgEquiv.opOp R A).toAlgHom a) =
      (AlgEquiv.opOp R A).toAlgHom (d a) := by
  simp only [LinearEquiv.conj_apply_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply,
    coe_opLinearEquiv_symm, coe_opLinearEquiv, unop_op]
