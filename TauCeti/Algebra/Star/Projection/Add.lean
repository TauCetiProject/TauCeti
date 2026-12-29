/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Orthogonal summands of star projections

If `e`, `e + x` and `e + y` are star projections with `x y = 0`, then so is `e + x + y`
(`IsStarProjection.add_add_of_mul_eq_zero`); since `x` and `y` are self-adjoint, also `y x = 0`.
The idempotent part follows from the identities
`e x + x e + x x = x` and `e y + y e + y y = y` (`IsIdempotentElem.mul_add_mul_add_mul_eq`).

A finite sum of star projections with pairwise zero products is a star projection
(`IsStarProjection.sum_of_mul_eq_zero`). If `q` and pairwise star-orthogonal `p i` (`i ∈ s`) are
star projections with `p i * q = p i`, then the residual `q - ∑ i ∈ s, p i` is a star projection
(`IsStarProjection.sub_sum_of_mul_eq_left`).
-/

public section

open scoped Function StarRing

variable {R : Type*} [NonUnitalNonAssocRing R] [StarRing R] {e x y : R}

/-- If `e`, `e + x` and `e + y` are star projections and `x y = 0`, then `e + x + y` is a star
projection. -/
theorem IsStarProjection.add_add_of_mul_eq_zero (he : IsStarProjection e)
    (hex : IsStarProjection (e + x)) (hey : IsStarProjection (e + y)) (hxy : x * y = 0) :
    IsStarProjection (e + x + y) := by
  have hys := hey.isSelfAdjoint.of_add_right he.isSelfAdjoint
  have hyx : y * x = 0 := by
    simpa only [hys.star_eq] using
      (hex.isSelfAdjoint.of_add_right he.isSelfAdjoint).star_mul_eq_zero_of_mul_eq_zero hxy
  refine ⟨?_, hex.isSelfAdjoint.add hys⟩
  have hx := he.isIdempotentElem.mul_add_mul_add_mul_eq hex.isIdempotentElem
  have hy := he.isIdempotentElem.mul_add_mul_add_mul_eq hey.isIdempotentElem
  rw [IsIdempotentElem]
  simp only [mul_add, add_mul, hxy, hyx, he.isIdempotentElem.eq, add_zero]
  calc _ = e + (e * x + x * e + x * x) + (e * y + y * e + y * y) := by abel
    _ = e + x + y := by rw [hx, hy]

/-- A finite sum of star projections with pairwise zero products is a star projection. -/
theorem IsStarProjection.sum_of_mul_eq_zero {R ι : Type*} [NonUnitalSemiring R] [StarRing R]
    {s : Finset ι} {p : ι → R} (hp : ∀ i ∈ s, IsStarProjection (p i))
    (h : (s : Set ι).Pairwise fun i j ↦ p i * p j = 0) : IsStarProjection (∑ i ∈ s, p i) :=
  .sum hp fun i hi j hj hij ↦ ((hp i hi).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
    (hp j hj).isSelfAdjoint).mpr (h hi hj hij)

/-- If `q` and the `p i` (`i ∈ s`) are star projections with the `p i` pairwise star-orthogonal
and absorbed on the right by `q` (`p i * q = p i`), then the residual `q - ∑ i ∈ s, p i` is a
star projection. -/
theorem IsStarProjection.sub_sum_of_mul_eq_left {R ι : Type*} [NonUnitalRing R] [StarRing R]
    {s : Finset ι} {q : R} {p : ι → R} (hq : IsStarProjection q)
    (hp : ∀ i ∈ s, IsStarProjection (p i)) (hpo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on p))
    (hpq : ∀ i ∈ s, p i * q = p i) :
    IsStarProjection (q - ∑ i ∈ s, p i) :=
  (IsStarProjection.sum hp hpo).sub_of_mul_eq_left hq <| by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hpq
