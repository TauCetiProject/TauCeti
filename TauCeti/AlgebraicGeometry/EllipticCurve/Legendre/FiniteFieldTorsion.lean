/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# A subgroup `ℤ/2 × ℤ/4` of a Legendre curve over a finite field

Let `F` be a finite field with `2 ≠ 0` and let `η ∈ F` with `η ≠ 0` and `η² ≠ 1`. The Legendre
curve `y² = x (x - 1) (x - η²)` is elliptic, and its three points of order two are `(0, 0)`,
`(1, 0)` and `(η², 0)`. By the halving criterion for split cubics
(`TauCeti.scaledLegendre_halving_iff_squares`), the point `(e, 0)` at a root `e` is twice a point
of `F` exactly when the differences of `e` from the three roots are squares. One of the three
root points always passes this test:

* if `-1` is a square, the differences at `0` are `0`, `-1` and `-η²`;
* if `1 - η²` is a square, the differences at `1` are `1`, `0` and `1 - η²`;
* otherwise `-1` and `1 - η²` are both nonsquares, so their product `η² - 1` is a square in the
  finite field, and the differences at `η²` are `η²`, `η² - 1` and `0`.

A half `Q` of that root point has order `4`, and either of the other two root points is a point
`T` of order `2` different from `2 • Q`, so `T` and `Q` generate a copy of `ℤ/2 × ℤ/4`
(`TauCeti.exists_injective_zmod_two_prod_zmod_four`). In particular `8` divides the number of
points of the curve over `F`.

The parameter is taken to be a square, `η²`, so that the third root point passes the test in the
last case. For a nonsquare parameter the conclusion can fail: the curve `y² = x (x - 1) (x - 3)`
over `𝔽₅` has only `4` points.

## Main results

* `TauCeti.exists_two_nsmul_eq_scaledLegendreRootPoint`: one of the three points of order two of
  `y² = x (x - 1) (x - η²)` is twice a point.
* `TauCeti.legendre_two_by_four_subgroup`: the points of `y² = x (x - 1) (x - η²)` over `F`
  contain a subgroup isomorphic to `ℤ/2 × ℤ/4`.
* `TauCeti.eight_dvd_pointCount_legendre_sq`: `8` divides the number of points of
  `y² = x (x - 1) (x - η²)` over `F`.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, §6, Lemma 6.3. The paper treats prime fields in
  which `-1` is a nonsquare; the branch in which `-1` is a square is added here.
-/

public section

namespace TauCeti

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] {η : F}

/-- **A point of order two is a double.** Over a finite field with `2 ≠ 0`, for `η ≠ 0` and
`η² ≠ 1`, one of the three points `(0, 0)`, `(1, 0)` and `(η², 0)` of order two on
`y² = x (x - 1) (x - η²)` is twice a point. -/
theorem exists_two_nsmul_eq_scaledLegendreRootPoint (h2 : (2 : F) ≠ 0) (hη : η ≠ 0)
    (hη₁ : η ^ 2 ≠ 1) :
    ∃ (j : Fin 3) (Q : (scaledLegendre 1 (η ^ 2)).toAffine.Point),
      2 • Q = scaledLegendreRootPoint one_ne_zero (pow_ne_zero 2 hη) hη₁ j := by
  have : (scaledLegendre (1 : F) (η ^ 2)).IsElliptic :=
    (isElliptic_scaledLegendre_iff_ne_zero _ _ h2).mpr ⟨one_ne_zero, pow_ne_zero 2 hη, hη₁⟩
  -- By the halving criterion, a root point is a double when its three root differences are
  -- squares.
  have key (j : Fin 3) (hj : IsSquare (![0, 1, 1 * η ^ 2] j) ∧
      IsSquare (![0, 1, 1 * η ^ 2] j - 1) ∧ IsSquare (![0, 1, 1 * η ^ 2] j - 1 * η ^ 2)) :
      ∃ (j : Fin 3) (Q : (scaledLegendre 1 (η ^ 2)).toAffine.Point),
        2 • Q = scaledLegendreRootPoint one_ne_zero (pow_ne_zero 2 hη) hη₁ j :=
    ⟨j, by
      rw [scaledLegendreRootPoint_eq_some]
      exact (scaledLegendre_halving_iff_squares _).mpr hj⟩
  by_cases hm : IsSquare (-1 : F)
  · refine key 0 ⟨.zero, by simpa using hm, ?_⟩
    simpa [neg_mul] using hm.mul (IsSquare.sq η)
  by_cases h₁ : IsSquare (1 - η ^ 2)
  · exact key 1 (by simpa using h₁)
  · -- Here `-1` and `1 - η²` are nonsquares, so the quadratic character is `-1` at both and their
    -- product `η² - 1` is a square.
    have := Fintype.ofFinite F
    have h₀ : η ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hη₁
    refine key 2 ⟨by simpa using IsSquare.sq η, ?_, by simp⟩
    simp only [Matrix.cons_val, one_mul]
    rw [← quadraticChar_one_iff_isSquare h₀,
      show η ^ 2 - 1 = -1 * (1 - η ^ 2) by ring, map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr hm, quadraticChar_neg_one_iff_not_isSquare.mpr h₁]
    norm_num

/-- **A subgroup `ℤ/2 × ℤ/4` of a Legendre curve over a finite field.** Over a finite field with
`2 ≠ 0`, for `η ≠ 0` and `η² ≠ 1`, the points of the Legendre curve `y² = x (x - 1) (x - η²)`
contain a subgroup isomorphic to `ℤ/2 × ℤ/4`. -/
theorem legendre_two_by_four_subgroup (h2 : (2 : F) ≠ 0) (hη : η ≠ 0) (hη₁ : η ^ 2 ≠ 1) :
    ∃ f : ZMod 2 × ZMod 4 →+ (legendre (η ^ 2)).toAffine.Point, Function.Injective f := by
  rw [← scaledLegendre_one]
  obtain ⟨j, Q, hQ⟩ := exists_two_nsmul_eq_scaledLegendreRootPoint h2 hη hη₁
  set T := scaledLegendreRootPoint (one_ne_zero (α := F)) (pow_ne_zero 2 hη) hη₁
  -- The root point after the halved one is a point of order two different from `2 • Q`.
  have hj : j + 1 ≠ j := by fin_cases j <;> decide
  obtain ⟨f, hf, -⟩ := exists_injective_zmod_two_prod_zmod_four (T := T (j + 1)) (Q := Q)
    (two_nsmul_scaledLegendreRootPoint ..)
    (by rw [show 4 = 2 * 2 from rfl, mul_nsmul, hQ, two_nsmul_scaledLegendreRootPoint])
    (scaledLegendreRootPoint_ne_zero _ _ _ _) (hQ ▸ scaledLegendreRootPoint_ne_zero _ _ _ _)
    (hQ ▸ (scaledLegendreRootPoint_injective ..).ne hj)
  exact ⟨f, hf⟩

omit [DecidableEq F] in
/-- **Eight divides the point count.** Over a finite field with `2 ≠ 0`, for `η ≠ 0` and
`η² ≠ 1`, the number of points of `y² = x (x - 1) (x - η²)`, the point at infinity included, is
divisible by `8`. -/
theorem eight_dvd_pointCount_legendre_sq (h2 : (2 : F) ≠ 0) (hη : η ≠ 0) (hη₁ : η ^ 2 ≠ 1) :
    8 ∣ (legendre (η ^ 2)).pointCount := by
  classical
  have : (legendre (η ^ 2)).IsElliptic :=
    (isElliptic_legendre_iff_ne_zero _ h2).mpr ⟨pow_ne_zero 2 hη, hη₁⟩
  obtain ⟨f, hf⟩ := legendre_two_by_four_subgroup h2 hη hη₁
  rw [pointCount_eq_card_point]
  simpa [Nat.card_prod, Nat.card_zmod] using AddSubgroup.card_dvd_of_injective f hf

end TauCeti
