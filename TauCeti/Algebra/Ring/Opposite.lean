/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Opposite

/-!
# Opposite rings and ring homomorphisms

The canonical equivalence `RingEquiv.opOp A` identifies a semiring with its double opposite.
The inverse-pair instances here allow semilinear maps along this equivalence to invert and compose.
The lemma `RingHom.surjective_op_iff` transfers surjectivity between a ring homomorphism and its
opposite. The lemma `MulOpposite.op_mul_op_eq_op_mul_op_add_neg_op` transfers a commutation relation
`x * y = y * x + a` to the opposite ring, where the correction changes sign.
-/

public section

namespace TauCeti

/-- The canonical double-opposite ring equivalence and its inverse form an inverse pair. -/
instance opOpRingHomInvPair (A : Type*) [Semiring A] :
    RingHomInvPair (RingHomClass.toRingHom (RingEquiv.opOp A))
      (RingHomClass.toRingHom (RingEquiv.opOp A).symm) :=
  RingHomInvPair.of_ringEquiv (RingEquiv.opOp A)

/-- The inverse double-opposite ring equivalence and the forward equivalence form
an inverse pair. -/
instance opOpRingHomInvPairSymm (A : Type*) [Semiring A] :
    RingHomInvPair (RingHomClass.toRingHom (RingEquiv.opOp A).symm)
      (RingHomClass.toRingHom (RingEquiv.opOp A)) :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.opOp A)

end TauCeti

namespace RingHom

/-- A ring homomorphism is surjective on opposite rings exactly when it is surjective
on the original rings. -/
@[simp]
theorem surjective_op_iff {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    Function.Surjective f.op ↔ Function.Surjective f :=
  ⟨fun h ↦ MulOpposite.unop_surjective.comp (h.comp MulOpposite.op_surjective),
    fun h ↦ MulOpposite.op_surjective.comp (h.comp MulOpposite.unop_surjective)⟩

end RingHom

namespace MulOpposite

/-- A commutation relation holds in the opposite ring with the negated correction. -/
theorem op_mul_op_eq_op_mul_op_add_neg_op {A : Type*} [NonUnitalNonAssocRing A] {x y a : A}
    (h : x * y = y * x + a) : op x * op y = op y * op x + -op a := by
  rw [← op_mul, ← op_mul, h, op_add, add_neg_cancel_right]

end MulOpposite
