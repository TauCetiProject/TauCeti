/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Regular.Basic

/-!
# Idempotents with a one-sided inverse

In a monoid, an idempotent `e` with a left inverse or a right inverse is `1`, and so is that
inverse. For a two-sided inverse the first statement is Mathlib's
`IsIdempotentElem.iff_eq_one_of_isUnit`.
-/

public section

namespace IsIdempotentElem

variable {M : Type*} [Monoid M] {e b : M}

/-- An idempotent `e` of a monoid with a left inverse `b` is `1`, and so is `b`. -/
theorem eq_one_and_eq_one_of_left_inverse (he : IsIdempotentElem e) (h : b * e = 1) :
    e = 1 ∧ b = 1 := by
  obtain rfl := (isLeftRegular_of_mul_eq_one h).mul_left_eq_self_iff.mp he.eq
  exact ⟨rfl, by rwa [mul_one] at h⟩

/-- An idempotent `e` of a monoid with a right inverse `b` is `1`, and so is `b`. -/
theorem eq_one_and_eq_one_of_right_inverse (he : IsIdempotentElem e) (h : e * b = 1) :
    e = 1 ∧ b = 1 := by
  obtain rfl := (isRightRegular_of_mul_eq_one h).mul_right_eq_self_iff.mp he.eq
  exact ⟨rfl, by rwa [one_mul] at h⟩

end IsIdempotentElem
