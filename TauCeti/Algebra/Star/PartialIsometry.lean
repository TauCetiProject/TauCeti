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
star projections, and the converse in a ring with a proper star. This file adds the order and
corner theory of partial isometries in a star-ordered ring. The Hilbert-space characterizations
are in `TauCeti/Analysis/InnerProductSpace/PartialIsometry.lean`.

## Main statements

* `IsStarPartialIsometry.of_star_mul_self_eq`: in a ring with a proper star, `u` is a partial
  isometry once `star u * u` equals a star projection.
* `IsStarPartialIsometry.of_mul_star_self_eq_one'`: a coisometry, `u * star u = 1`, is a partial
  isometry in any `MulOneClass`, without the associativity that Mathlib's
  `IsStarPartialIsometry.of_mul_star_self_eq_one` assumes.
* `IsStarPartialIsometry.mul_eq_self_of_mul_star_self_le`: a partial isometry `u` is fixed by
  left multiplication by any star projection `p ≥ u * star u`;
  `mul_eq_self_of_star_mul_self_le` is the version for right multiplication and `star u * u`.
  Conversely, `IsStarPartialIsometry.mul_star_self_le_of_mul_eq_self` and
  `IsStarPartialIsometry.star_mul_self_le_of_mul_eq_self` bound the final and initial
  projections by any star projection fixing `u`.
* `IsStarPartialIsometry.star_mul_self_mul_star_mul_self_of_mul_eq`: if a partial isometry `w`
  extends a partial isometry `v`, `w * (star v * v) = v`, then the initial projection of `v` lies
  under that of `w`.
* `IsStarPartialIsometry.mul_mul_eq_self_of_le`: a partial isometry whose initial and final
  projections lie below a star projection `q` lies in the corner `q R q`.
* `IsStarPartialIsometry.star_mul_mul_eq`: if the final projection of a partial isometry `u`
  lies below a star projection `q`, then `star u * q * u = star u * u`.
* `IsStarPartialIsometry.star_mul_eq_zero_iff`: two partial isometries `v`, `w` have
  orthogonal final projections exactly when `star v * w = 0`.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), the treatment of
  partial isometries and the polar decomposition.
-/

public section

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

/-- A coisometry, that is an element with `u * star u = 1`, is a partial isometry. Unlike
Mathlib's `IsStarPartialIsometry.of_mul_star_self_eq_one`, this needs no associativity. -/
theorem of_mul_star_self_eq_one' [MulOneClass R] [Star R] {u : R} (h : u * star u = 1) :
    IsStarPartialIsometry u := by
  rw [isStarPartialIsometry_iff, h, one_mul]

/-- In a ring with a proper star, if `star u * u = p` for a star projection `p`, then `u` is a
partial isometry. -/
theorem of_star_mul_self_eq [NonUnitalRing R] [StarRing R] [IsProperStar R]
    {u p : R} (hp : IsStarProjection p) (h : star u * u = p) : IsStarPartialIsometry u :=
  isStarPartialIsometry_iff_isStarProjection_star_mul_self.mpr (h ▸ hp)

/-- In a star-ordered ring with a proper star, a partial isometry `u` is fixed by left
multiplication by any star projection `p` above its final projection: `u * star u ≤ p` implies
`p * u = u`. -/
theorem mul_eq_self_of_mul_star_self_le [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : u * star u ≤ p) : p * u = u :=
  hu.mul_eq_self_of_mul_mul_star_self_eq
    ((hu.isStarProjection_mul_star_self.le_iff_mul_eq_right hp).mp h)

/-- In a star-ordered ring with a proper star, a partial isometry `u` is fixed by right
multiplication by any star projection `p` above its initial projection: `star u * u ≤ p` implies
`u * p = u`. -/
theorem mul_eq_self_of_star_mul_self_le [NonUnitalRing R] [StarRing R]
    [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {u p : R} (hu : IsStarPartialIsometry u)
    (hp : IsStarProjection p) (h : star u * u ≤ p) : u * p = u :=
  hu.mul_eq_self_of_star_mul_self_mul_eq
    ((hu.isStarProjection_star_mul_self.le_iff_mul_eq_left hp).mp h)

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

/-- In a star-ordered ring with a proper star, a partial isometry `u` whose initial and final
projections lie below a star projection `q` lies in the corner `q R q`: `q * u * q = u`. -/
theorem mul_mul_eq_self_of_le [NonUnitalRing R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] [IsProperStar R] {u q : R} (hu : IsStarPartialIsometry u)
    (hq : IsStarProjection q) (h₁ : star u * u ≤ q) (h₂ : u * star u ≤ q) : q * u * q = u := by
  rw [hu.mul_eq_self_of_mul_star_self_le hq h₂, hu.mul_eq_self_of_star_mul_self_le hq h₁]

/-- In a star-ordered ring with a proper star, compressing a star projection `q` above the final
projection of a partial isometry `u` gives its initial projection: `u * star u ≤ q` implies
`star u * q * u = star u * u`. -/
theorem star_mul_mul_eq [NonUnitalRing R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] [IsProperStar R] {u q : R} (hu : IsStarPartialIsometry u)
    (hq : IsStarProjection q) (h : u * star u ≤ q) : star u * q * u = star u * u := by
  rw [mul_assoc, hu.mul_eq_self_of_mul_star_self_le hq h]

end IsStarPartialIsometry
