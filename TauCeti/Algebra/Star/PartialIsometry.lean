/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Projection
public import Mathlib.Algebra.Star.PartialIsometry

/-!
# Partial isometries in a star semigroup

Mathlib's `IsStarPartialIsometry u` says that `u * star u * u = u`. For a bounded operator on a
Hilbert space this is the usual notion: `star u * u` is then the orthogonal projection onto the
initial space of `u`, and `u` is isometric there and zero on its orthogonal complement. Mathlib
proves that the adjoint of a partial isometry is one, that its initial and final projections are
star projections, and the converse in a ring with a proper star. This file adds:
* criteria for being a partial isometry, and the partial isometry `v * star v * v` with the same
  initial and final projections as an element `v` for which these are idempotent;
* when a partial isometry is fixed by an element that fixes its initial or final projection;
* when two partial isometries have orthogonal final projections, and when they are
  star-orthogonal;
* when the initial projections of a partial isometry and of an extension compare;
* in a star-ordered ring, that the initial and final projections lie below every star
  projection fixing `u`.

The Hilbert-space characterizations are in
`TauCeti/Analysis/InnerProductSpace/PartialIsometry.lean`.

## Main statements

* `IsStarPartialIsometry.of_star_mul_self_eq`: in a ring with a proper star, `u` is a partial
  isometry once `star u * u` equals a star projection.
* `IsStarPartialIsometry.mul_star_self_le_of_mul_eq_self` and
  `IsStarPartialIsometry.star_mul_self_le_of_mul_eq_self`: the final and initial projections of
  a partial isometry `u` lie below any star projection fixing `u` on the left and on the right.
  The converse needs no partial isometry: in `TauCeti/Algebra/Order/Star/Basic.lean`,
  `StarOrderedRing.mul_eq_self_of_mul_star_self_le` and
  `StarOrderedRing.mul_eq_self_of_star_mul_self_le` fix every `u` with `u * star u ≤ p` on the
  left and with `star u * u ≤ p` on the right, and `IsIdempotentElem.mul_mul_eq_self_of_le` and
  `IsIdempotentElem.star_mul_mul_eq_star_mul_self` give the corner statements.
* `IsStarPartialIsometry.star_mul_self_mul_star_mul_self_of_mul_eq`: if a partial isometry `w`
  extends a partial isometry `v`, `w * (star v * v) = v`, then the initial projection of `v` lies
  under that of `w`.
* `IsStarPartialIsometry.star_mul_eq_zero_iff`: two partial isometries `v`, `w` have
  orthogonal final projections exactly when `star v * w = 0`.
* `IsStarPartialIsometry.isStarOrtho_iff`: two partial isometries are star-orthogonal exactly when
  their initial projections and their final projections are orthogonal.
* `IsStarPartialIsometry.mul_star_self_mul_self`: if `star v * v` and `v * star v` are idempotent,
  then `v * star v * v` is a partial isometry; its initial and final projections are those of `v`
  (`IsIdempotentElem.star_mul_star_self_mul_self`, `IsIdempotentElem.mul_star_self_mul_self_star`).
  `IsStarPartialIsometry.mul_star_self_mul_self_of_eq` states the three facts together.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), the treatment of
  partial isometries and the polar decomposition.
-/

public section

open scoped StarRing

variable {R : Type*}

namespace IsStarPartialIsometry

section Semigroup

variable [Semigroup R] [StarMul R] {u : R}

/-- The defining equation of a partial isometry, reassociated: `u * (star u * u) = u`. -/
theorem mul_star_mul_self_assoc (hu : IsStarPartialIsometry u) : u * (star u * u) = u := by
  rw [← mul_assoc, hu.mul_star_mul_self]

/-- If `p` fixes the final projection of a partial isometry `u` from the left, then it fixes `u`:
`p * (u * star u) = u * star u` implies `p * u = u`. -/
theorem mul_eq_self_of_mul_mul_star_self_eq (hu : IsStarPartialIsometry u) {p : R}
    (hp : p * (u * star u) = u * star u) : p * u = u := by
  rw [← hu.mul_star_mul_self, ← mul_assoc, hp]

/-- If `p` fixes the initial projection of a partial isometry `u` from the right, then it fixes
`u`: `star u * u * p = star u * u` implies `u * p = u`. -/
theorem mul_eq_self_of_star_mul_self_mul_eq (hu : IsStarPartialIsometry u) {p : R}
    (hp : star u * u * p = star u * u) : u * p = u := by
  rw [← hu.mul_star_mul_self_assoc, mul_assoc, hp]

/-- If `star v * v` is idempotent, then `v * star v * v` has the same initial projection
`star v * v` as `v`. -/
theorem _root_.IsIdempotentElem.star_mul_star_self_mul_self {v : R}
    (h : IsIdempotentElem (star v * v)) :
    star (v * star v * v) * (v * star v * v) = star v * v := by
  have h' : star v * v * (star v * v) = star v * v := h
  calc _ = star v * v * (star v * v) * (star v * v) := by
        simp only [star_mul, star_star, mul_assoc]
    _ = _ := by rw [h', h']

/-- If `v * star v` is idempotent, then `v * star v * v` has the same final projection
`v * star v` as `v`. -/
theorem _root_.IsIdempotentElem.mul_star_self_mul_self_star {v : R}
    (h : IsIdempotentElem (v * star v)) :
    v * star v * v * star (v * star v * v) = v * star v := by
  simpa only [star_star, star_mul, mul_assoc] using
    (IsIdempotentElem.star_mul_star_self_mul_self (v := star v) (by rwa [star_star]))

/-- If `v * star v` is idempotent, then `v * star v * v` is a partial isometry. When `star v * v`
is idempotent too, it has the same initial and final projections as `v`. -/
theorem mul_star_self_mul_self {v : R} (h : IsIdempotentElem (v * star v)) :
    IsStarPartialIsometry (v * star v * v) := by
  rw [isStarPartialIsometry_iff, h.mul_star_self_mul_self_star, ← mul_assoc, h.eq]

/-- If `star v * v = p` and `v * star v = q` for idempotents `p` and `q`, then `v * star v * v` is
a partial isometry with initial projection `p` and final projection `q`. -/
theorem mul_star_self_mul_self_of_eq {v p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hvp : star v * v = p) (hvq : v * star v = q) :
    IsStarPartialIsometry (v * star v * v) ∧ star (v * star v * v) * (v * star v * v) = p ∧
      v * star v * v * star (v * star v * v) = q := by
  subst hvp hvq
  exact ⟨mul_star_self_mul_self hq, hp.star_mul_star_self_mul_self, hq.mul_star_self_mul_self_star⟩

end Semigroup

/-- Two partial isometries `v`, `w` have orthogonal final projections,
`(v * star v) * (w * star w) = 0`, if and only if `star v * w = 0`. -/
theorem star_mul_eq_zero_iff [SemigroupWithZero R] [StarMul R] {v w : R}
    (hv : IsStarPartialIsometry v) (hw : IsStarPartialIsometry w) :
    star v * w = 0 ↔ v * star v * (w * star w) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc v * star v * (w * star w) = v * (star v * w) * star w := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · calc star v * w = star v * v * star v * (w * star w * w) := by
          rw [hv.star_mul_mul_star_self, hw.mul_star_mul_self]
      _ = star v * (v * star v * (w * star w)) * w := by simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]

/-- Two partial isometries are star-orthogonal exactly when their initial projections and their
final projections are orthogonal. -/
theorem isStarOrtho_iff [NonUnitalSemiring R] [StarRing R] {v w : R}
    (hv : IsStarPartialIsometry v) (hw : IsStarPartialIsometry w) :
    v ⋆⟂ w ↔ star v * v * (star w * w) = 0 ∧ v * star v * (w * star w) = 0 := by
  have h := hv.star.star_mul_eq_zero_iff hw.star
  simp only [star_star] at h
  rw [_root_.isStarOrtho_iff', h, hv.star_mul_eq_zero_iff hw]

/-- In a ring with a proper star, if `star u * u = p` for a star projection `p`, then `u` is a
partial isometry. -/
theorem of_star_mul_self_eq [NonUnitalRing R] [StarRing R] [IsProperStar R]
    {u p : R} (hp : IsStarProjection p) (h : star u * u = p) : IsStarPartialIsometry u :=
  isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (h ▸ hp)

/-- In a star-ordered ring with a proper star, a star projection `p` fixing a partial isometry `u`
on the left lies above its final projection: `p * u = u` implies `u * star u ≤ p`. -/
theorem mul_star_self_le_of_mul_eq_self [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : p * u = u) : u * star u ≤ p :=
  (hu.isStarProjection_mul_star_self.le_iff_mul_eq_right hp).mpr (by rw [← mul_assoc, h])

/-- In a star-ordered ring with a proper star, a star projection `p` fixing a partial isometry `u`
on the right lies above its initial projection: `u * p = u` implies `star u * u ≤ p`. -/
theorem star_mul_self_le_of_mul_eq_self [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : u * p = u) : star u * u ≤ p :=
  (hu.isStarProjection_star_mul_self.le_iff_mul_eq_left hp).mpr (by rw [mul_assoc, h])

/-- In a ring with a proper star, if a partial isometry `w` extends a partial isometry `v`, that is
`w * (star v * v) = v`, then the initial projection of `v` lies under that of `w`:
`star w * w * (star v * v) = star v * v`. -/
theorem star_mul_self_mul_star_mul_self_of_mul_eq [NonUnitalRing R] [StarRing R]
    [IsProperStar R] {v w : R} (hv : IsStarPartialIsometry v) (hw : IsStarPartialIsometry w)
    (h : w * (star v * v) = v) : star w * w * (star v * v) = star v * v := by
  have hP := hv.isStarProjection_star_mul_self
  have hQ := hw.isStarProjection_star_mul_self
  set P := star v * v
  set Q := star w * w with hQ_def
  have h1 : P * Q * P = P := by
    calc P * Q * P = star (w * P) * (w * P) := by
          rw [star_mul, hP.isSelfAdjoint.star_eq]; simp only [hQ_def, mul_assoc]
      _ = P := by rw [h]
  -- With `y = P - Q * P`, `star y * y = P - P * Q * P = 0`.
  have hy : star (P - Q * P) * (P - Q * P) = 0 := by
    rw [star_sub, star_mul Q P, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
    calc (P - P * Q) * (P - Q * P) = P * P - P * Q * P - P * Q * P + P * (Q * Q) * P := by
          noncomm_ring
      _ = 0 := by rw [hQ.isIdempotentElem.eq, h1, hP.isIdempotentElem.eq]; abel
  rw [star_mul_self_eq_zero, sub_eq_zero] at hy
  exact hy.symm

end IsStarPartialIsometry
