/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite

/-!
# Algebra homomorphisms from commutative algebras into opposites

For a commutative semiring the algebra map to its opposite is surjective.
For homomorphisms out of a commutative algebra, commutativity of the domain supplies the
commutation hypothesis of `AlgHom.toOpposite`.
-/

public section

/-- Every element of the opposite of a commutative semiring comes from a scalar. -/
theorem MulOpposite.surjective_algebraMap (R : Type*) [CommSemiring R] :
    Function.Surjective (algebraMap R Rᵐᵒᵖ) := by
  intro x
  exact ⟨x.unop, by rw [MulOpposite.algebraMap_apply, Algebra.algebraMap_self_apply,
    MulOpposite.op_unop]⟩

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
