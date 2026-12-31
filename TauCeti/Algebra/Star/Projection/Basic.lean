/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.GroupWithZero.Idempotent
import TauCeti.Algebra.Star.Basic
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Star projections with nonzero left cancellation

With nonzero left cancellation and an antimultiplicative involution, the only star projections
are zero and one (`TauCeti.isStarProjection_iff_eq_zero_or_one`).

In a semigroup with an antimultiplicative involution acting faithfully on a type, two star
projections with the same fixed points are equal (`IsStarProjection.eq_of_forall_smul_eq_self_iff`).
-/

public section

/-- With nonzero left cancellation and an antimultiplicative involution, the only star
projections are zero and one. -/
theorem TauCeti.isStarProjection_iff_eq_zero_or_one {A : Type*}
    [MonoidWithZero A] [StarMul A] [IsLeftCancelMulZero A] (p : A) :
    IsStarProjection p ↔ p = 0 ∨ p = 1 := by
  rw [isStarProjection_iff, IsIdempotentElem.iff_eq_zero_or_one]
  refine and_iff_left_of_imp ?_
  rintro (rfl | rfl)
  · exact isSelfAdjoint_iff.mpr TauCeti.star_zero_of_starMul
  · exact (IsStarProjection.one A).isSelfAdjoint

/-- Two star projections in a semigroup with an antimultiplicative involution acting faithfully on
a type are equal if they have the same fixed points. -/
theorem IsStarProjection.eq_of_forall_smul_eq_self_iff {M X : Type*} [Semigroup M] [StarMul M]
    [SemigroupAction M X] [FaithfulSMul M X] {P Q : M} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (h : ∀ x : X, P • x = x ↔ Q • x = x) : P = Q := by
  have hmul : ∀ {A B : M}, IsStarProjection B →
      (∀ x : X, B • x = x → A • x = x) → A * B = B :=
    fun {A B} hB hBA => eq_of_smul_eq_smul (α := X) fun x => by
      rw [mul_smul]
      exact hBA (B • x) (by rw [← mul_smul, hB.isIdempotentElem.eq])
  have hPQ : P * Q = Q := hmul hQ fun x hx => (h x).2 hx
  have hQP : Q * P = P := hmul hP fun x hx => (h x).1 hx
  exact hP.isSelfAdjoint.eq_of_mul_eq_right (e := P) hQ.isSelfAdjoint
    hP.isIdempotentElem.eq hP.isIdempotentElem.eq hPQ hQP
