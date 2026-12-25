/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.Height.Naive
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Polynomial.SupNorm.MahlerMeasure

/-!
# Comparison of naive height, Mahler measure, and absolute height

The naive height of an algebraic number is the coefficient sup norm of its primitive minimal
polynomial, while its Mahler measure records the sizes of the roots as well as the leading
coefficient. The standard coefficient estimate and Landau's inequality compare these two size
functions in terms of the degree of the rational minimal polynomial.

The statements include transcendental elements under the conventions that their primitive
minimal polynomial is `1`, their rational minimal polynomial is `0`, and both heights are `1`.
Using `mahlerMeasure_eq_absMulHeight₁_pow`, the same estimates give lower and upper bounds on
the degree-th power of the absolute multiplicative height in terms of `naiveHeight`. In a number
field `K` of degree `n` this bounds the naive height of `x` by `2ⁿ` times the relative height
`Height.mulHeight₁ x`.

## References

* J.-H. Evertse, *Diophantine Approximation* (2019), Chapter 6, Theorem 6.1.
* Xiaorun Wu, *Diophantine geometry, week 08: arithmetic heights* (2023), Lemma 3.3.
-/

public section

open Height Module NumberField Polynomial

namespace TauCeti

variable {F : Type*} [Field F] [CharZero F]

/-- The rational minimal polynomial has the same degree as the primitive minimal polynomial
mapped to `ℂ`. -/
private theorem natDegree_map_primitiveMinpoly (x : F) :
    ((primitiveMinpoly x).map (Int.castRingHom ℂ)).natDegree = (minpoly ℚ x).natDegree := by
  rw [natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)),
    natDegree_primitiveMinpoly]

/-- The naive height is at most the middle binomial coefficient times the Mahler measure. -/
theorem naiveHeight_le_choose_natDegree_div_two_mul_mahlerMeasure (x : F) :
    naiveHeight x ≤
      (minpoly ℚ x).natDegree.choose ((minpoly ℚ x).natDegree / 2) * mahlerMeasure x := by
  rw [naiveHeight_def, mahlerMeasure_def,
    ← supNorm_map _ (Int.castRingHom ℂ),
    ← natDegree_map_primitiveMinpoly x]
  exact supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure _

/-- The naive height is at most `2 ^ d` times the Mahler measure, where `d` is the degree of the
rational minimal polynomial. -/
theorem naiveHeight_le_two_pow_mul_mahlerMeasure (x : F) :
    naiveHeight x ≤ 2 ^ (minpoly ℚ x).natDegree * mahlerMeasure x := by
  rw [naiveHeight_def, mahlerMeasure_def,
    ← supNorm_map _ (Int.castRingHom ℂ),
    ← natDegree_map_primitiveMinpoly x]
  exact supNorm_le_two_pow_natDegree_mul_mahlerMeasure _

/-- Landau's inequality for an algebraic number: its Mahler measure is at most its naive height
times the square root of one plus the degree of its rational minimal polynomial. -/
theorem mahlerMeasure_le_sqrt_natDegree_add_one_mul_naiveHeight (x : F) :
    mahlerMeasure x ≤ Real.sqrt ((minpoly ℚ x).natDegree + 1) * naiveHeight x := by
  rw [naiveHeight_def, mahlerMeasure_def,
    ← supNorm_map _ (Int.castRingHom ℂ),
    ← natDegree_map_primitiveMinpoly x]
  exact mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _

/-- The naive height is at most `2 ^ d` times `absMulHeight₁ x ^ d`, where `d` is the
degree of the rational minimal polynomial of `x`. -/
theorem naiveHeight_le_two_pow_mul_absMulHeight₁_pow (x : F) :
    naiveHeight x ≤ 2 ^ (minpoly ℚ x).natDegree * absMulHeight₁ x ^ (minpoly ℚ x).natDegree := by
  rw [← mahlerMeasure_eq_absMulHeight₁_pow]
  exact naiveHeight_le_two_pow_mul_mahlerMeasure x

/-- In a number field of degree `n`, the naive height of `x` is at most `2ⁿ` times the relative
height of `x`. -/
theorem naiveHeight_le_two_pow_finrank_mul_mulHeight₁ {K : Type*} [Field K] [NumberField K]
    (x : K) : naiveHeight x ≤ 2 ^ finrank ℚ K * mulHeight₁ x := by
  have hd : (minpoly ℚ x).natDegree ≤ finrank ℚ K := minpoly.natDegree_le x
  rw [← absMulHeight₁_pow_finrank x]
  refine (naiveHeight_le_two_pow_mul_absMulHeight₁_pow x).trans (mul_le_mul
    (pow_le_pow_right₀ one_le_two hd) (pow_le_pow_right₀ (one_le_absMulHeight₁ x) hd)
    (pow_nonneg (zero_le_one.trans (one_le_absMulHeight₁ x)) _) (by positivity))

/-- The `d`-th power of the absolute multiplicative height is at most the naive height times
`Real.sqrt (d + 1)`, where `d` is the degree of the rational minimal polynomial. -/
theorem absMulHeight₁_pow_le_sqrt_natDegree_add_one_mul_naiveHeight (x : F) :
    absMulHeight₁ x ^ (minpoly ℚ x).natDegree ≤
      Real.sqrt ((minpoly ℚ x).natDegree + 1) * naiveHeight x := by
  rw [← mahlerMeasure_eq_absMulHeight₁_pow]
  exact mahlerMeasure_le_sqrt_natDegree_add_one_mul_naiveHeight x

end TauCeti
