/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.GroupWithZero.Idempotent
import TauCeti.Algebra.Group.Idempotent

/-!
# Star projections in products

Star projections in a product are characterized coordinatewise. The product has only zero, one,
and the two coordinate projections exactly when the projections in each factor are zero and one.
This holds for monoids with zero whose star reverses multiplication and whose nonzero elements
left-cancel.

The absence of zero divisors alone is insufficient. On the chain `0 < m < 1`, take addition
to be maximum, multiplication to be minimum, and star to be the identity. This gives a semiring
with no zero divisors, since the minimum of two nonzero elements is nonzero. The element `m`
is a self-adjoint idempotent, so `(m, 0)` is a star projection distinct from zero, one, and
the two coordinate projections.
-/

public section

/-- An element of a product is a star projection exactly when both coordinates are. -/
@[simp]
theorem Prod.isStarProjection_iff {A B : Type*} [Mul A] [Star A] [Mul B] [Star B]
    (x : A × B) : IsStarProjection x ↔ IsStarProjection x.1 ∧ IsStarProjection x.2 := by
  simp only [_root_.isStarProjection_iff, Prod.isIdempotentElem_iff, isSelfAdjoint_iff,
    Prod.ext_iff, Prod.fst_star, Prod.snd_star]
  tauto

/-- The product has only the four coordinate choices exactly when each factor has only
zero and one as star projections. -/
theorem TauCeti.forall_isStarProjection_prod_iff_factors {A B : Type*}
    [Mul A] [Zero A] [One A] [Star A] [Mul B] [Zero B] [One B] [Star B] :
    (∀ x : A × B, IsStarProjection x ↔ x = 0 ∨ x = 1 ∨ x = (1, 0) ∨ x = (0, 1)) ↔
      (∀ p : A, IsStarProjection p ↔ p = 0 ∨ p = 1) ∧
        (∀ q : B, IsStarProjection q ↔ q = 0 ∨ q = 1) := by
  constructor
  · intro h
    have hzero := (Prod.isStarProjection_iff (0 : A × B)).mp ((h 0).mpr (Or.inl rfl))
    constructor
    · intro p
      have hp := h (p, 0)
      simp [Prod.ext_iff] at hp
      tauto
    · intro q
      have hq := h (0, q)
      simp [Prod.ext_iff] at hq
      tauto
  · rintro ⟨hA, hB⟩ x
    simp only [Prod.isStarProjection_iff, hA, hB, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_one, Prod.snd_one]
    tauto

/-- With nonzero left cancellation and an involutive star reversing multiplication, a monoid
with zero has only zero and one as star projections. -/
theorem TauCeti.isStarProjection_iff_eq_zero_or_one {A : Type*}
    [MonoidWithZero A] [StarMul A] [IsLeftCancelMulZero A] (p : A) :
    IsStarProjection p ↔ p = 0 ∨ p = 1 := by
  refine ⟨fun hp ↦ hp.isIdempotentElem.eq_zero_or_one, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨.zero, isSelfAdjoint_iff.mpr (by simpa only [mul_zero] using star_star_mul (0 : A) 0)⟩
  · exact .one A

/-- In the product of two monoids with zero, involutive multiplicative star, and nonzero left
cancellation, the star projections are zero, one, and the two coordinate projections. -/
theorem Prod.isStarProjection_iff_eq_zero_or_one_or_coordinate {A B : Type*}
    [MonoidWithZero A] [StarMul A] [IsLeftCancelMulZero A]
    [MonoidWithZero B] [StarMul B] [IsLeftCancelMulZero B] (x : A × B) :
    IsStarProjection x ↔ x = 0 ∨ x = 1 ∨ x = (1, 0) ∨ x = (0, 1) :=
  TauCeti.forall_isStarProjection_prod_iff_factors.mpr
    ⟨TauCeti.isStarProjection_iff_eq_zero_or_one, TauCeti.isStarProjection_iff_eq_zero_or_one⟩ x
