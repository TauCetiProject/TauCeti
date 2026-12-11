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
The lemma `RingHom.op_comp_op_eq_op_comp_op` carries a commuting square of ring homomorphisms to
the square of their opposites.
The lemma `RingHom.surjective_op_iff` transfers surjectivity between a ring homomorphism and its
opposite. The lemma `TauCeti.op_mul_op_eq_add_neg_op` transports a commutator relation to the
opposite ring.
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

/-- In the opposite ring, the correction term of a commutator relation changes sign. -/
theorem op_mul_op_eq_add_neg_op {R : Type*} [AddGroup R] [Mul R] {x y a : R}
    (h : x * y = y * x + a) :
    MulOpposite.op x * MulOpposite.op y =
      MulOpposite.op y * MulOpposite.op x + -MulOpposite.op a := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, h, MulOpposite.op_add, add_neg_cancel_right]

end TauCeti

namespace RingHom

/-- A commuting square `h ∘ f = f' ∘ g` of ring homomorphisms gives the commuting square of their
opposites. -/
theorem op_comp_op_eq_op_comp_op {R S R' S' : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [NonAssocSemiring R'] [NonAssocSemiring S'] {f : R →+* S} {g : R →+* R'} {h : S →+* S'}
    {f' : R' →+* S'} (hsq : h.comp f = f'.comp g) :
    (RingHom.op h).comp (RingHom.op f) = (RingHom.op f').comp (RingHom.op g) :=
  RingHom.ext fun x ↦ congrArg MulOpposite.op (RingHom.congr_fun hsq x.unop)

/-- A ring homomorphism is surjective on opposite rings exactly when it is surjective
on the original rings. -/
@[simp]
theorem surjective_op_iff {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    Function.Surjective f.op ↔ Function.Surjective f :=
  ⟨fun h ↦ MulOpposite.unop_surjective.comp (h.comp MulOpposite.op_surjective),
    fun h ↦ MulOpposite.op_surjective.comp (h.comp MulOpposite.unop_surjective)⟩

end RingHom
