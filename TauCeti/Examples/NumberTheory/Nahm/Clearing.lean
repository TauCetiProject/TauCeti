/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Nahm.Clearing
public import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Checks for the clearing polynomials of the Nahm equations

The clearing polynomial of an integral matrix `M = d A`,
`Pᵢ(Y) = (1 - Yᵢ ^ d) ∏ⱼ Yⱼ ^ max(-Mᵢⱼ, 0) - εᵢ ∏ⱼ Yⱼ ^ max(Mᵢⱼ, 0)`, clears the negative powers
in the coherent Nahm equations `1 - yᵢ ^ d = εᵢ ∏ⱼ yⱼ ^ Mᵢⱼ`, so that on tuples of units its zeros
are exactly the solutions. The checks compute it in small cases with `ε = 1` and show what the
clearing preserves and what it does not.

* For `M = 2` and `d = 1` it is `1 - Y - Y²`, with derivative `-1 - 2Y`. Its zero `φ⁻¹` is the
  positive solution of the equation of `A = 2`, and the derivative there is `-√5`. At this zero
  `y P'(y) = -Bₘ` for the cleared matrix `Bₘ = (1 - y) M + d y = 2 - y`; this is the identity
  `P'(y) = -c (d A + d x / (1 - x)) / y`, with `c = 1 - x`, that turns the nondegeneracy of a
  solution into the invertibility of the Jacobian.
* For `M = -1` and `d = 1` it is `(1 - Y) Y - 1`: the negative exponent is cleared by the factor
  `Y`, so the value at `0` is `-1`.
* For `M = ((-1, 1), (1, -1))` and `d = 1` both polynomials vanish at the origin, which is not a
  tuple of units: zeros of the clearing polynomials solve the equations only on the torus.
* For `d = 0` the polynomial of `M = 2` is the monomial `-Y²`, which vanishes nowhere on the torus,
  so it encodes no root lift.
* For `A = 1 / 2`, `d = 2` and `M = 1` it is `1 - Y² - Y`. Its zero `y = φ⁻¹ = (√5 - 1) / 2`
  gives the coordinate `x = y² = (3 - √5) / 2`, with `1 - x = y`; at the other square root `-y` of
  `x` the polynomial takes the value `2y`, so `-y` is not a zero.
* With no coordinates the cleared matrix is empty, with determinant `1`, and the coordinates
  generate `ℚ` itself.

## References

* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §3A, equation (25).
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, equation (36).
-/

public section

open MvPolynomial Matrix
open scoped goldenRatio

namespace TauCeti.Examples

/-- *test_two*: for `M = 2` and `d = 1` the clearing polynomial is `1 - Y - Y²`. -/
theorem nahmClearingPolynomial_two :
    nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0 = 1 - X 0 - X 0 ^ 2 := by
  simp [nahmClearingPolynomial_def]

/-- *test_two_pderiv*: the derivative of `1 - Y - Y²` is `-1 - 2Y`. -/
theorem pderiv_nahmClearingPolynomial_two :
    pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = -1 - 2 * X 0 := by
  rw [nahmClearingPolynomial_two]
  simp [Derivation.leibniz_pow]

/-- *test_golden*: the inverse golden ratio `φ⁻¹` is a zero of `1 - Y - Y²`. -/
theorem aeval_inv_goldenRatio_nahmClearingPolynomial_two :
    aeval (fun _ : Fin 1 ↦ φ⁻¹) (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = 0 := by
  rw [nahmClearingPolynomial_two]
  simp only [map_sub, map_one, map_pow, aeval_X]
  linear_combination -inv_goldenRatio_sq

/-- *test_golden_pderiv*: the derivative `-1 - 2Y` takes the value `-√5` at `φ⁻¹`. -/
example : aeval (fun _ : Fin 1 ↦ φ⁻¹)
    (pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0)) = -√5 := by
  rw [pderiv_nahmClearingPolynomial_two, inv_goldenRatio_eq_goldenRatio_sub_one]
  simp [Real.goldenRatio]
  ring

/-- *test_golden_cleared*: at the zero `y = φ⁻¹` the product `y P'(y)` is minus the cleared
matrix `Bₘ = (1 - y) 2 + y = 2 - y`. -/
example : φ⁻¹ * aeval (fun _ : Fin 1 ↦ φ⁻¹)
    (pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0)) = -(2 - φ⁻¹) := by
  rw [mul_aeval_pderiv_nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) (i := 0)
    aeval_inv_goldenRatio_nahmClearingPolynomial_two]
  simp
  ring

/-- *test_neg_one*: for `M = -1` and `d = 1` the clearing polynomial is `(1 - Y) Y - 1`. -/
theorem nahmClearingPolynomial_neg_one :
    nahmClearingPolynomial !![(-1 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0 = (1 - X 0) * X 0 - 1 := by
  simp [nahmClearingPolynomial_def]

/-- *test_neg_one_zero*: the polynomial `(1 - Y) Y - 1` takes the value `-1` at `0`. -/
example : eval 0 (nahmClearingPolynomial !![(-1 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = -1 := by
  simp [nahmClearingPolynomial_neg_one]

/-- *test_origin*: for `M = ((-1, 1), (1, -1))` and `d = 1` both clearing polynomials vanish at
the origin. -/
example (i : Fin 2) :
    eval 0 (nahmClearingPolynomial !![(-1 : ℤ), 1; 1, -1] 1 (fun _ ↦ (1 : ℚ)) i) = 0 := by
  fin_cases i <;> simp [nahmClearingPolynomial_def, Fin.prod_univ_two]

/-- *test_d_zero*: for `d = 0` the clearing polynomial of `M = 2` is `-Y²`. -/
theorem nahmClearingPolynomial_two_zero :
    nahmClearingPolynomial !![(2 : ℤ)] 0 (fun _ ↦ (1 : ℚ)) 0 = -X 0 ^ 2 := by
  simp [nahmClearingPolynomial_def]

/-- *test_d_zero_torus*: the polynomial `-Y²` vanishes at no point with a nonzero coordinate. -/
example (y : Fin 1 → ℚ) (hy : y 0 ≠ 0) :
    eval y (nahmClearingPolynomial !![(2 : ℤ)] 0 (fun _ ↦ (1 : ℚ)) 0) ≠ 0 := by
  simp [nahmClearingPolynomial_two_zero, hy]

/-- *test_half*: for `A = 1 / 2`, `d = 2` and `M = d A = 1` the clearing polynomial is
`1 - Y² - Y`. -/
theorem nahmClearingPolynomial_half :
    nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0 = 1 - X 0 ^ 2 - X 0 := by
  simp [nahmClearingPolynomial_def]

/-- *test_half_zero*: the inverse golden ratio `φ⁻¹` is a zero of `1 - Y² - Y`. -/
example :
    aeval (fun _ : Fin 1 ↦ φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) = 0 := by
  rw [nahmClearingPolynomial_half]
  simp only [map_sub, map_one, map_pow, aeval_X]
  linear_combination -inv_goldenRatio_sq

/-- *test_half_neg*: the polynomial `1 - Y² - Y` takes the value `2φ⁻¹` at `-φ⁻¹`. -/
theorem aeval_neg_inv_goldenRatio_nahmClearingPolynomial_half :
    aeval (fun _ : Fin 1 ↦ -φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) =
      2 * φ⁻¹ := by
  rw [nahmClearingPolynomial_half]
  simp only [map_sub, map_one, map_pow, aeval_X]
  linear_combination -inv_goldenRatio_sq

/-- *test_half_neg_ne_zero*: the point `-φ⁻¹` is not a zero of `1 - Y² - Y`. -/
example :
    aeval (fun _ : Fin 1 ↦ -φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) ≠
      0 := by
  rw [aeval_neg_inv_goldenRatio_nahmClearingPolynomial_half]
  exact (mul_pos two_pos (inv_pos.2 Real.goldenRatio_pos)).ne'

/-- *test_rank_zero*: with no coordinates the cleared matrix is empty, with determinant `1`. -/
example (d : ℕ) (y : Fin 0 → ℂ) :
    (nahmClearedMatrix (0 : Matrix (Fin 0) (Fin 0) ℤ) d y).det = 1 :=
  det_isEmpty

/-- *test_rank_zero_field*: no coordinates generate the bottom intermediate field `ℚ`. -/
example (y : Fin 0 → ℂ) : IntermediateField.adjoin ℚ (Set.range y) = ⊥ := by
  simp [Set.range_eq_empty]

end TauCeti.Examples
