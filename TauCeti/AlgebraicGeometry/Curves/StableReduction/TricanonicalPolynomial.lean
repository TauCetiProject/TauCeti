/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.NormNum

/-!
# The tricanonical Hilbert polynomial

We define `tricanonicalHilbertPolynomial` over `ℤ` using Mathlib's `Polynomial.C` and
`Polynomial.X`. We compute its constant and linear coefficients and its values at `0`, `1`,
and `2 * a`. This is the numerical profile used for tricanonically polarized stable curves of
genus at least two, but the formula is defined for all natural genera. For the geometric
construction, see Deligne and Mumford, *The irreducibility of the space of curves of given
genus*, §1, pp. 77–78.
-/

public section

namespace TauCeti

open Polynomial
open scoped Polynomial

/-- The numerical tricanonical Hilbert polynomial `(g - 1) (6 X - 1)`, with subtraction
in `ℤ` rather than `ℕ`. -/
noncomputable def tricanonicalHilbertPolynomial (g : ℕ) : ℤ[X] :=
  C ((g : ℤ) - 1) * (C 6 * X - 1)

/-- The tricanonical Hilbert polynomial at an integer `a` is `(g - 1) * (6 * a - 1)`. -/
@[simp] theorem tricanonicalHilbertPolynomial_eval (g : ℕ) (a : ℤ) :
    (tricanonicalHilbertPolynomial g).eval a = ((g : ℤ) - 1) * (6 * a - 1) := by
  rw [tricanonicalHilbertPolynomial]
  simp only [eval_C_mul, eval_sub, eval_X, eval_one]

/-- The coefficient of `X` in the tricanonical Hilbert polynomial is `6 * (g - 1)`. -/
@[simp] theorem tricanonicalHilbertPolynomial_coeff_one (g : ℕ) :
    (tricanonicalHilbertPolynomial g).coeff 1 = 6 * ((g : ℤ) - 1) := by
  rw [tricanonicalHilbertPolynomial, coeff_C_mul, coeff_sub, coeff_C_mul_X]
  norm_num [coeff_one, mul_comm]

/-- The constant coefficient of the tricanonical Hilbert polynomial is `1 - g`. -/
@[simp] theorem tricanonicalHilbertPolynomial_coeff_zero (g : ℕ) :
    (tricanonicalHilbertPolynomial g).coeff 0 = 1 - (g : ℤ) := by
  rw [coeff_zero_eq_eval_zero]
  simp

/-- The value of the tricanonical Hilbert polynomial at `0` is `1 - g`. -/
theorem tricanonicalHilbertPolynomial_eval_zero (g : ℕ) :
    (tricanonicalHilbertPolynomial g).eval 0 = 1 - (g : ℤ) := by
  rw [← coeff_zero_eq_eval_zero, tricanonicalHilbertPolynomial_coeff_zero]

/-- The value of the tricanonical Hilbert polynomial at `1` is `5 * (g - 1)`. -/
theorem tricanonicalHilbertPolynomial_eval_one (g : ℕ) :
    (tricanonicalHilbertPolynomial g).eval 1 = 5 * ((g : ℤ) - 1) := by
  rw [tricanonicalHilbertPolynomial_eval, mul_comm ((g : ℤ) - 1)]
  norm_num

/-- The value at `2 * a` is `(g - 1) * (12 * a - 1)`, the numerical profile for the product
polarization on the graph of an isomorphism of stable curves. -/
theorem tricanonicalHilbertPolynomial_eval_two_mul (g : ℕ) (a : ℤ) :
    (tricanonicalHilbertPolynomial g).eval (2 * a) = ((g : ℤ) - 1) * (12 * a - 1) := by
  rw [tricanonicalHilbertPolynomial_eval, ← mul_assoc]
  norm_num

end TauCeti
