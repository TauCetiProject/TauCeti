/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.Quadratic
public import TauCeti.NumberTheory.Nahm.Clearing
public import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Checks for the clearing polynomials of the Nahm equations

The clearing polynomial of an integral matrix `M = d A`,
`Pᵢ(Y) = (1 - Yᵢ ^ d) ∏ⱼ Yⱼ ^ max(-Mᵢⱼ, 0) - εᵢ ∏ⱼ Yⱼ ^ max(Mᵢⱼ, 0)`, encodes the coherent Nahm
equations on tuples of units. With `ε = 1`:

* for `d = 1` and `M = 2` it is `1 - Y - Y²`, with derivative `-1 - 2Y`. Its zero `φ⁻¹` is the
  positive solution for `A = 2`, the derivative there is `-√5`, and `y P'(y) = -Bₘ` for the
  cleared matrix `Bₘ = (1 - y) M + d y`, which is `P'(y) = -c (d A + d x / (1 - x)) / y` with
  `c = 1 - x`;
* for `d = 1` and `M = -1` it is `(1 - Y) Y - 1`, with value `-1` at `0`, because the negative
  exponent is cleared by the factor `Y`;
* for `M = ((-1, 1), (1, -1))` and `d = 1` the origin is a zero of both polynomials, but not a
  tuple of units: the equivalence with the coherent equations holds only on the torus;
* for `d = 0` the polynomial of `M = 2` is the monomial `-Y²`, which has no zero on the torus and
  encodes no root lift;
* for `A = 1 / 2`, `d = 2` and `M = 1` it is `1 - Y² - Y`. Its zero `y = φ⁻¹ = (√5 - 1) / 2` has
  `x = y² = (3 - √5) / 2` and `1 - x = y`, while the other square root `-y` of `x` is not a zero.

The Jacobian criterion for a general polynomial system: for `P = X² - 2` at `√2` the Jacobian is
`2√2 ≠ 0`, so `√2` is integral over `ℚ` and generates a finite extension, of degree two. In rank
zero the cleared matrix is empty with determinant `1`, and the coordinate field is `ℚ` itself.

These are the checks of HabiroNahmSeries README §1.3 for the clearing polynomials.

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

/-- *test_two*: for `d = 1` and `M = 2` the clearing polynomial is `1 - Y - Y²`. -/
example : nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0 = 1 - X 0 - X 0 ^ 2 := by
  simp [nahmClearingPolynomial_def]

/-- *test_two_pderiv*: its derivative is `-1 - 2Y`; dropping the minus sign of the clearing
polynomial would reverse it. -/
example : pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = -1 - 2 * X 0 := by
  simp [nahmClearingPolynomial_def, Derivation.leibniz_pow]

/-- *test_neg_one*: for `d = 1` and `M = -1` the clearing polynomial is `(1 - Y) Y - 1`, which
takes the value `-1` at `0`: the negative exponent is cleared by the factor `Y`. -/
example : nahmClearingPolynomial !![(-1 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0 = (1 - X 0) * X 0 - 1 := by
  simp [nahmClearingPolynomial_def]

example : eval 0 (nahmClearingPolynomial !![(-1 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = -1 := by
  simp [nahmClearingPolynomial_def]

/-- *test_origin*: for `M = ((-1, 1), (1, -1))` and `d = 1` the origin is a zero of both clearing
polynomials, although it is not a tuple of units. -/
example (i : Fin 2) :
    eval 0 (nahmClearingPolynomial !![(-1 : ℤ), 1; 1, -1] 1 (fun _ ↦ (1 : ℚ)) i) = 0 := by
  fin_cases i <;> simp [nahmClearingPolynomial_def, Fin.prod_univ_two]

/-- *test_d_zero*: for `d = 0` the clearing polynomial of `M = 2` is the monomial `-Y²`, which has
no zero on the torus. -/
example : nahmClearingPolynomial !![(2 : ℤ)] 0 (fun _ ↦ (1 : ℚ)) 0 = -X 0 ^ 2 := by
  simp [nahmClearingPolynomial_def]

/-- *test_golden*: for `A = 2` and `d = 1` the inverse golden ratio `φ⁻¹` is a zero of
`1 - Y - Y²`, and the derivative there is `-1 - 2φ⁻¹ = -√5`. -/
example :
    aeval (fun _ : Fin 1 ↦ φ⁻¹) (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0) = 0 := by
  have h := inv_goldenRatio_sq
  generalize φ⁻¹ = y at h ⊢
  simp [nahmClearingPolynomial_def]
  linear_combination -h

example : aeval (fun _ : Fin 1 ↦ φ⁻¹)
    (pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0)) = -√5 := by
  rw [inv_goldenRatio_eq_goldenRatio_sub_one]
  simp [nahmClearingPolynomial_def, Derivation.leibniz_pow, Real.goldenRatio]
  ring

/-- *test_golden_cleared*: at the zero `y = φ⁻¹` the cleared matrix is
`Bₘ = (1 - y) 2 + y = 2 - y`, and `y P'(y) = -Bₘ`: this is `P'(y) = -c (d A + d x / (1 - x)) / y`
with `c = 1 - x`. -/
example : φ⁻¹ * aeval (fun _ : Fin 1 ↦ φ⁻¹)
    (pderiv 0 (nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ)) 0)) = -(2 - φ⁻¹) := by
  have h := inv_goldenRatio_sq
  generalize φ⁻¹ = y at h ⊢
  rw [mul_aeval_pderiv_nahmClearingPolynomial !![(2 : ℤ)] 1 (fun _ ↦ (1 : ℚ))
    (y := fun _ : Fin 1 ↦ y) (i := 0) (by simp [nahmClearingPolynomial_def]; linear_combination -h)]
  simp
  ring

/-- *test_half*: for `A = 1 / 2`, `d = 2` and `M = d A = 1` the clearing polynomial is
`1 - Y² - Y`, and `y = φ⁻¹` is a zero, with `x = y² = 1 - y`. -/
example :
    aeval (fun _ : Fin 1 ↦ φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) = 0 := by
  have h := inv_goldenRatio_sq
  generalize φ⁻¹ = y at h ⊢
  simp [nahmClearingPolynomial_def]
  linear_combination -h

/-- *test_half_neg*: the other square root `-φ⁻¹` of `x` is not a zero: the polynomial takes the
value `2φ⁻¹` there. -/
example :
    aeval (fun _ : Fin 1 ↦ -φ⁻¹) (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) ≠
      0 := by
  have h := inv_goldenRatio_sq
  have hpos : 0 < φ⁻¹ := inv_pos.2 Real.goldenRatio_pos
  generalize φ⁻¹ = y at h hpos ⊢
  have hP : aeval (fun _ : Fin 1 ↦ -y)
      (nahmClearingPolynomial !![(1 : ℤ)] 2 (fun _ ↦ (1 : ℚ)) 0) = 2 * y := by
    simp [nahmClearingPolynomial_def]
    linear_combination -h
  rw [hP]
  exact (mul_pos two_pos hpos).ne'

/-- *test_sqrt_two*: the Jacobian criterion. For `P = X² - 2` at `√2` the Jacobian is
`2√2 ≠ 0`, so `√2` is integral over `ℚ` and `ℚ(√2)` is a finite extension, of degree two. -/
example : aeval (fun _ : Fin 1 ↦ √2)
    (jacobian fun _ : Fin 1 ↦ (X 0 ^ 2 - C 2 : MvPolynomial (Fin 1) ℚ)) = 2 * √2 := by
  simp [jacobian_eq_det, Derivation.leibniz_pow]

example : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {√2}) :=
  IntermediateField.adjoin.finiteDimensional <| isIntegral_of_isUnit_aeval_jacobian
    (p := fun _ : Fin 1 ↦ (X 0 ^ 2 - C 2 : MvPolynomial (Fin 1) ℚ)) (x := fun _ ↦ √2)
    (fun _ ↦ by simp) (by simp [jacobian_eq_det, Derivation.leibniz_pow]) 0

example : Module.finrank ℚ (IntermediateField.adjoin ℚ {√2}) = 2 :=
  IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare (a := (2 : ℚ))
    (by simp) (by exact_mod_cast Nat.prime_two.not_isSquare ∘ Rat.isSquare_natCast_iff.mp)

/-- *test_rank_zero*: with no coordinates the cleared matrix is empty, its determinant is `1`,
and the coordinate field is `ℚ` itself. -/
example (d : ℕ) (y : Fin 0 → ℂ) :
    (nahmClearedMatrix (0 : Matrix (Fin 0) (Fin 0) ℤ) d y).det = 1 :=
  det_isEmpty

example (y : Fin 0 → ℂ) : IntermediateField.adjoin ℚ (Set.range y) = ⊥ := by
  simp [Set.range_eq_empty]

end TauCeti.Examples
