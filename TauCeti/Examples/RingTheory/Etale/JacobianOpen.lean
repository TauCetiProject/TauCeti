/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.RingTheory.Etale.JacobianOpen
import TauCeti.FieldTheory.IntermediateField.Quadratic

/-!
# Checks for the Jacobian criterion

A common zero of a square system of polynomials over a field at which the Jacobian determinant is
not a zero divisor has separable, hence integral, coordinates
(`TauCeti.isSeparable_of_aeval_jacobian_mem_nonZeroDivisors`). For the single polynomial
`P = X² - 2` at `√2` the Jacobian is `P'(√2) = 2√2`, a nonzero real number, so `√2` is separable and
integral over `ℚ` (`TauCeti.isSeparable_of_aeval_eq_zero_of_det_ne_zero`), and `ℚ(√2)` is a finite
extension of `ℚ`. Its degree is two, since `2` is not a square in `ℚ`.
-/

public section

open MvPolynomial

namespace TauCeti.Examples

/-- *test_sqrt_two_jacobian*: the Jacobian of `X² - 2` at `√2` is `2√2`. -/
theorem aeval_sqrt_two_jacobian :
    aeval (fun _ : Fin 1 ↦ √2)
      (jacobian fun _ : Fin 1 ↦ (X 0 ^ 2 - C 2 : MvPolynomial (Fin 1) ℚ)) = 2 * √2 := by
  simp [jacobian_eq_det, Derivation.leibniz_pow]

/-- *test_sqrt_two_separable*: `√2` is separable over `ℚ`, since the determinant of the
one-by-one matrix of partial derivatives of `X² - 2` at `√2` is `2√2 ≠ 0`. -/
example : IsSeparable ℚ √2 :=
  isSeparable_of_aeval_eq_zero_of_det_ne_zero
    (f := fun _ : Fin 1 ↦ (X 0 ^ 2 - C 2 : MvPolynomial (Fin 1) ℚ)) (a := fun _ ↦ √2)
    (fun _ ↦ by simp) (by rw [← aeval_jacobian, aeval_sqrt_two_jacobian]; positivity) 0

/-- *test_sqrt_two_finite*: the field `ℚ(√2)` is finite-dimensional over `ℚ`. -/
example : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {√2}) :=
  IntermediateField.adjoin.finiteDimensional <| IsSeparable.isIntegral <|
    isSeparable_of_aeval_jacobian_mem_nonZeroDivisors
      (p := fun _ : Fin 1 ↦ (X 0 ^ 2 - C 2 : MvPolynomial (Fin 1) ℚ)) (x := fun _ ↦ √2)
      (fun _ ↦ by simp) (by rw [aeval_sqrt_two_jacobian]; simp) 0

/-- *test_sqrt_two_degree*: the field `ℚ(√2)` has degree two over `ℚ`. -/
example : Module.finrank ℚ (IntermediateField.adjoin ℚ {√2}) = 2 :=
  IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare (a := (2 : ℚ))
    (by simp) (by exact_mod_cast Nat.prime_two.not_isSquare ∘ Rat.isSquare_natCast_iff.mp)

end TauCeti.Examples
