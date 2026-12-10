/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.Ring.Parity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.TwoTorsion

/-!
# A half of `(0, 0)` on `y² = x³ - x`

Let `K` be a field with `2 ≠ 0` and choose `i ∈ K` with `i² = -1`. On the Legendre curve
`y² = x (x - 1) (x + 1) = x³ - x`, written as the scaled Legendre equation with `d = 1` and
`l = -1` (which is `TauCeti.legendre (-1)` by `TauCeti.scaledLegendre_one`), the pair
`(i, 1 - i)` is a point: `(1 - i)² = -2 i = i (i - 1) (i + 1)`. Its tangent meets the curve again
at `(0, 0)`, so it is a half of the point of order two at the zero root and has exact order four.
Its three split descent classes are those of `i`, `i - 1` and `i + 1`.

Over a finite field with `q` elements, such an `i` exists exactly when `q ≢ 3 mod 4`
(`FiniteField.isSquare_neg_one_iff`), in particular when `q ≡ 5 mod 8`. The choice of `i` is
preserved by field embeddings, and so is the half.

## Main definitions

* `TauCeti.scaledLegendreNegOneHalf`: the point `(i, 1 - i)` of `y² = x (x - 1) (x + 1)`.

## Main results

* `TauCeti.two_nsmul_scaledLegendreNegOneHalf`: twice the point is `(0, 0)`.
* `TauCeti.addOrderOf_scaledLegendreNegOneHalf`: the point has exact order four.
* `TauCeti.scaledLegendreSquareClassEquiv_μ₀_scaledLegendreNegOneHalf`: its split descent
  classes are `([i], [i - 1], [i + 1])`.
* `TauCeti.mapAlong_scaledLegendreNegOneHalf`: field embeddings carry the half chosen by `i` to
  the half chosen by the image of `i`.

## Reference

M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
sums*, Ann. of Math. 191 (2020), 355–392, proof of Lemma 6.5, p. 370.
-/

public section

namespace TauCeti

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {i : K}

private theorem ne_zero_of_sq_eq_neg_one (hi : i ^ 2 = -1) : i ≠ 0 := by
  rintro rfl
  simp at hi

private theorem sub_one_ne_zero_of_sq_eq_neg_one (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    i - 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h] at hi
  exact h2 (by linear_combination hi)

private theorem add_one_ne_zero_of_sq_eq_neg_one (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    i + 1 ≠ 0 := by
  intro h
  rw [eq_neg_of_add_eq_zero_left h] at hi
  exact h2 (by linear_combination hi)

/-- For `i² = -1` and `2 ≠ 0`, the pair `(i, 1 - i)` is nonsingular on
`y² = x (x - 1) (x + 1)`. -/
theorem nonsingular_scaledLegendreNegOneHalf (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    (scaledLegendre (1 : K) (-1)).toAffine.Nonsingular i (1 - i) := by
  rw [nonsingular_iff', equation_scaledLegendre_iff]
  refine ⟨by linear_combination (1 - i) * hi, Or.inr ?_⟩
  -- The partial derivative in `y` is `2 (1 - i)`, and `i = 1` would force `2 = 0`.
  simpa only [a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, add_zero, ← neg_sub i] using
    mul_ne_zero h2 (neg_ne_zero.mpr (sub_one_ne_zero_of_sq_eq_neg_one h2 hi))

/-- The chosen half `(i, 1 - i)` of `(0, 0)` on `y² = x (x - 1) (x + 1)`, for `i² = -1` and
`2 ≠ 0`. -/
def scaledLegendreNegOneHalf (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    (scaledLegendre (1 : K) (-1)).toAffine.Point :=
  .some _ _ (nonsingular_scaledLegendreNegOneHalf h2 hi)

/-- The affine coordinates of the chosen half. -/
theorem scaledLegendreNegOneHalf_eq_some (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    scaledLegendreNegOneHalf h2 hi =
      .some i (1 - i) (nonsingular_scaledLegendreNegOneHalf h2 hi) :=
  (rfl)

/-- The first coordinate of the chosen half is `i`. -/
@[simp] theorem xCoord_scaledLegendreNegOneHalf (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    (scaledLegendreNegOneHalf h2 hi).xCoord = i :=
  Point.xCoord_some _

/-- The second coordinate of the chosen half is `1 - i`. -/
@[simp] theorem yCoord_scaledLegendreNegOneHalf (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    (scaledLegendreNegOneHalf h2 hi).yCoord = 1 - i :=
  Point.yCoord_some _

/-- The split descent classes of the chosen half, in the root order `0, 1, -1`, are those of
`i`, `i - 1` and `i + 1`. -/
@[simp]
theorem scaledLegendreSquareClassEquiv_μ₀_scaledLegendreNegOneHalf
    [(scaledLegendre (1 : K) (-1)).IsElliptic] (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    scaledLegendreSquareClassEquiv one_ne_zero (neg_ne_zero.mpr one_ne_zero)
        (neg_one_ne_one_of_two_ne_zero h2)
        ((scaledLegendre (1 : K) (-1)).toAffine.μ₀ (scaledLegendreNegOneHalf h2 hi)) =
      (QuotientGroup.mk (Units.mk0 i (by exact ne_zero_of_sq_eq_neg_one hi)),
       QuotientGroup.mk (Units.mk0 (i - 1) (by exact sub_one_ne_zero_of_sq_eq_neg_one h2 hi)),
       QuotientGroup.mk (Units.mk0 (i + 1) (by exact add_one_ne_zero_of_sq_eq_neg_one h2 hi))) := by
  have hi₂ : i ≠ 1 * -1 := by
    simpa only [one_mul, ← sub_eq_add_neg, sub_neg_eq_add, ne_eq, ← eq_neg_iff_add_eq_zero]
      using add_one_ne_zero_of_sq_eq_neg_one h2 hi
  rw [scaledLegendreNegOneHalf_eq_some, μ₀_some, scaledLegendreSquareClassEquiv_μX_of_ne _ _ _
    (ne_zero_of_sq_eq_neg_one hi) (sub_ne_zero.mp (sub_one_ne_zero_of_sq_eq_neg_one h2 hi)) hi₂]
  simp only [one_mul, sub_neg_eq_add]

/-- Transport along a field embedding preserves the chosen half, with `i` mapped into the target
field. -/
theorem mapAlong_scaledLegendreNegOneHalf {L : Type*} [Field L] (f : K →+* L)
    (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    cast (congrArg (fun W : WeierstrassCurve L ↦ W.toAffine.Point)
      (by simp : (scaledLegendre (1 : K) (-1)).map f = scaledLegendre 1 (-1)))
      ((scaledLegendreNegOneHalf h2 hi).mapAlong f f.injective) =
        scaledLegendreNegOneHalf (i := f i) (by simpa [map_ofNat] using (map_ne_zero f).mpr h2)
          (by simpa using congrArg f hi) := by
  simp [scaledLegendreNegOneHalf_eq_some, Point.cast_some]

variable [DecidableEq K]

/-- The chosen half doubles to the point `(0, 0)` at the zero root. -/
@[simp] theorem two_nsmul_scaledLegendreNegOneHalf (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    2 • scaledLegendreNegOneHalf h2 hi =
      scaledLegendreRootPoint one_ne_zero (neg_ne_zero.mpr one_ne_zero)
        (neg_one_ne_one_of_two_ne_zero h2) 0 := by
  rw [scaledLegendreNegOneHalf_eq_some, two_nsmul_some_eq_scaledLegendreRootPoint_zero_iff]
  linear_combination hi

/-- The chosen half has exact additive order four. -/
@[simp] theorem addOrderOf_scaledLegendreNegOneHalf (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    addOrderOf (scaledLegendreNegOneHalf h2 hi) = 4 := by
  refine addOrderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · simp
  · simp only [pow_succ', mul_nsmul, two_nsmul_scaledLegendreNegOneHalf,
      two_nsmul_scaledLegendreRootPoint, smul_zero]

end TauCeti
