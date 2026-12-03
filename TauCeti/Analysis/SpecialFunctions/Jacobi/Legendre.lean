/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The Jacobi polynomials with parameters `0, 0` are the Legendre polynomials

The Jacobi polynomial `Pₙ^{(0,0)}` is the Legendre polynomial `Pₙ`. Mathlib has the Legendre
polynomials as the shifted Legendre polynomials `P*ₙ` on `[0, 1]`, with `Pₙ(x) = P*ₙ((1 - x)/2)`.
This file proves `Pₙ^{(0,0)}(x) = P*ₙ((1 - x)/2)` as an identity of real polynomials, by comparing
the Rodrigues formula of the Jacobi polynomials (`Polynomial.jacobi_rodrigues`) with Rodrigues'
formula `(d/dx)ⁿ (x² - 1)ⁿ = 2ⁿ n! Pₙ(x)` (`Polynomial.iterate_derivative_X_sq_sub_one_pow`).

## Main results

* `Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp`: `Pₙ^{(0,0)} = P*ₙ((1 - X)/2)`.

## References

* NIST Digital Library of Mathematical Functions, Table 18.3.1 and equation 18.5.5.
-/

public section

open scoped Nat

namespace Polynomial

/-- **Legendre polynomials as Jacobi polynomials.** The Jacobi polynomial `Pₙ^{(0,0)}` is the
Legendre polynomial `Pₙ(x) = P*ₙ((1 - x)/2)`, where `P*ₙ` is Mathlib's shifted Legendre polynomial
on `[0, 1]`. -/
theorem jacobi_zero_zero_eq_shiftedLegendre_comp (n : ℕ) :
    jacobi (0 : ℝ) 0 n =
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2) * (1 - X)) := by
  -- `(1 - t)ⁿ (1 + t)ⁿ = (-1)ⁿ (t² - 1)ⁿ`, the function differentiated in the Rodrigues formula
  have hfun : (fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) + 0) * (1 + t) ^ ((n : ℝ) + 0)) =
      fun t ↦ (C ((-1 : ℝ) ^ n) * (X ^ 2 - 1) ^ n).eval t := by
    funext t
    simp only [add_zero, Real.rpow_natCast, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
      eval_one, ← mul_pow]
    congr 1
    ring
  have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono
    fun x hx ↦ ?_)
  rw [Set.mem_ofPred_eq, jacobi_rodrigues 0 0 n hx.1 hx.2, hfun, Polynomial.iteratedDeriv,
    iterate_derivative_C_mul, iterate_derivative_X_sq_sub_one_pow, invOf_eq_inv, ← one_div]
  simp only [neg_zero, Real.rpow_zero, mul_one, eval_mul, eval_C]
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  generalize ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2) * (1 - X)) = P
  field_simp
  linear_combination P.eval x * h1

end Polynomial
