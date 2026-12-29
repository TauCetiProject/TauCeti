/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.AsymptoticForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Examples.RingTheory.MvPolynomial.FlatnessVector

/-!
# Asymptotic discriminants of three quadrics

In the coordinates `x = X 0`, `y = X 1`, `z = X 2`, and in the chart of the index `2`:

* for the ruled quadric `P = x y - z`, twice the asymptotic form of order two is `-2 α₀ α₁` and the
  discriminant is `1`. So, where `2 ≠ 0`, the second fundamental form is nondegenerate at every
  point, and the two asymptotic directions are those of the two lines through the point;
* for the cylinder `P = z - x²` the discriminant vanishes;
* for the cone `P = x² + y² - z²` the discriminant is the multiple `64 z² P` of `P`. It is not zero
  where `2 ≠ 0`, but it vanishes on the cone.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.Examples.AsymptoticForm

variable {R : Type*} [CommRing R]

private theorem succAbove_two_zero : (2 : Fin 3).succAbove 0 = 0 := rfl

private theorem succAbove_two_one : (2 : Fin 3).succAbove 1 = 1 := rfl

/-- For `x y - z`, the coefficients of the second fundamental form in the chart `2` are `0` and `0`
on the diagonal, and `-1` off the diagonal. -/
theorem asymptoticCoeff_quadric :
    asymptoticCoeff (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 0 0 = 0 ∧
      asymptoticCoeff (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 0 1 = -1 ∧
        asymptoticCoeff (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 1 1 = 0 := by
  simp only [asymptoticCoeff_def, FlatnessVector.polyGradient_quadric,
    FlatnessVector.hessian_quadric]
  simp [cross_apply, dotProduct, mulVec, Fin.sum_univ_three]

/-- For `x y - z`, twice the asymptotic form of order two in the chart `2` is `-2 α₀ α₁`. -/
theorem two_smul_asymptoticForm_quadric :
    2 • asymptoticForm (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 2 2 = -(2 * X 0 * X 1) := by
  obtain ⟨h₀₀, h₀₁, h₁₁⟩ := asymptoticCoeff_quadric (R := R)
  rw [two_smul_asymptoticForm_two, succAbove_two_zero, succAbove_two_one, h₀₀, h₀₁, h₁₁]
  simp
  ring

/-- The asymptotic discriminant of `x y - z` in the chart `2` is `1`. -/
theorem asymptoticDiscriminant_quadric :
    asymptoticDiscriminant (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 2 = 1 := by
  obtain ⟨h₀₀, h₀₁, h₁₁⟩ := asymptoticCoeff_quadric (R := R)
  rw [asymptoticDiscriminant_def, succAbove_two_zero, succAbove_two_one, h₀₀, h₀₁, h₁₁]
  simp

/-- The asymptotic discriminants of the cylinder `z - x²` vanish. -/
theorem asymptoticDiscriminant_cylinder [IsDomain R] (i : Fin 3) :
    asymptoticDiscriminant (X 2 - X 0 ^ 2 : MvPolynomial (Fin 3) R) i = 0 :=
  asymptoticDiscriminant_eq_zero_of_dotProduct_eq_zero (u := Pi.single 1 1) (by simp)
    (by simp [dotProduct, Fin.sum_univ_three, pderiv_X]) i

/-- The asymptotic discriminant of the cone `P = x² + y² - z²` in the chart `2` is `64 z² P`. -/
theorem asymptoticDiscriminant_cone :
    asymptoticDiscriminant (X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 : MvPolynomial (Fin 3) R) 2 =
      64 * X 2 ^ 2 * (X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2) := by
  have hN : polyGradient (X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 : MvPolynomial (Fin 3) R) =
      ![2 * X 0, 2 * X 1, -(2 * X 2)] := by
    ext1 i
    fin_cases i <;> simp [pderiv_X]
  have h₂ (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) R) = 0 := by
    rw [← map_ofNat C 2, pderiv_C]
  have hH : hessian pderiv (X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 : MvPolynomial (Fin 3) R) =
      !![2, 0, 0; 0, 2, 0; 0, 0, -2] := by
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, h₂]
  rw [asymptoticDiscriminant_eq_neg_mul, ← polyGradient_apply, hN, hH]
  simp [adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three]
  ring

end TauCeti.Examples.AsymptoticForm
