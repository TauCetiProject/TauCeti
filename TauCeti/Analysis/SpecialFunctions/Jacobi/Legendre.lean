/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues
import TauCeti.RingTheory.Polynomial.Jacobi.Recurrence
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
* `Polynomial.shiftedLegendre_map_eq_jacobi_comp`: `P*ₙ = Pₙ^{(0,0)}(1 - 2X)`.
* `Polynomial.shiftedLegendre_zero`, `Polynomial.shiftedLegendre_one`: the base polynomials.
* `Complex.legP_succ_succ`: Bonnet's recurrence for `Pₙ(z) = P*ₙ((1 - z)/2)` at complex arguments.
* `Polynomial.shiftedLegendre_succ_succ`: Bonnet's recurrence for the shifted Legendre
  polynomials, `(n + 2) P*ₙ₊₂ = (2n + 3) (1 - 2X) P*ₙ₊₁ - (n + 1) P*ₙ`, from the three-term
  recurrence of the Jacobi polynomials.

## References

* NIST Digital Library of Mathematical Functions, Table 18.3.1 and equations 18.5.5, 18.9.1.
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

/-- The shifted Legendre polynomial is the Jacobi polynomial with parameters `0, 0`,
composed with `1 - 2X`. -/
theorem shiftedLegendre_map_eq_jacobi_comp (n : ℕ) :
    (shiftedLegendre n).map (Int.castRingHom ℝ) =
      (jacobi (0 : ℝ) 0 n).comp (1 - 2 * X) := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp, comp_assoc]
  have hcomp : (C (1 / 2 : ℝ) * (1 - X)).comp (1 - 2 * X) = X := by
    simp only [mul_comp, C_comp, sub_comp, one_comp, X_comp]
    have hsub : (1 : ℝ[X]) - (1 - 2 * X) = C 2 * X := by simp only [map_ofNat]; ring
    rw [hsub, ← mul_assoc, ← C_mul]
    norm_num
  rw [hcomp, comp_X]

/-- The shifted Legendre polynomial of degree zero is `1`. -/
@[simp]
theorem shiftedLegendre_zero : shiftedLegendre 0 = 1 := by
  simp [shiftedLegendre]

/-- The shifted Legendre polynomial of degree one is `1 - 2X`. -/
@[simp]
theorem shiftedLegendre_one : shiftedLegendre 1 = 1 - 2 * X := by
  simp [shiftedLegendre, Finset.sum_range_succ]
  ring

/-- **Bonnet's recurrence** for the shifted Legendre polynomials (DLMF 18.9.1 at `α = β = 0`,
in the variable `(1 - x)/2`): `(n + 2) P*ₙ₊₂ = (2n + 3) (1 - 2X) P*ₙ₊₁ - (n + 1) P*ₙ`. -/
theorem shiftedLegendre_succ_succ (n : ℕ) :
    ((n : ℤ[X]) + 2) * shiftedLegendre (n + 2) =
      (2 * (n : ℤ[X]) + 3) * (1 - 2 * X) * shiftedLegendre (n + 1) -
        ((n : ℤ[X]) + 1) * shiftedLegendre n := by
  refine map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
  have hJ := congrArg (fun p => p.comp (1 - 2 * X)) (jacobi_succ_succ (0 : ℝ) 0 n)
  simp only [sub_comp, mul_comp, add_comp, C_comp, X_comp,
    ← shiftedLegendre_map_eq_jacobi_comp] at hJ
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast,
    Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X]
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_zero, map_one, add_zero,
    zero_pow two_ne_zero, sub_zero] at hJ
  have hne : (4 * ((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2)) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * (n + 1) * (n + 2) : ℕ) ≠ 0)
  refine mul_left_cancel₀ hne ?_
  linear_combination hJ

end Polynomial

namespace Complex

open Polynomial

/-- Bonnet's recurrence for the Legendre polynomials at `z`:
`(n + 2) Pₙ₊₂(z) = (2n + 3) z Pₙ₊₁(z) - (n + 1) Pₙ(z)`. -/
theorem legP_succ_succ (n : ℕ) (z : ℂ) :
    ((n : ℂ) + 2) * ((shiftedLegendre (n + 2)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) =
      (2 * n + 3) * z * ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) -
        ((n : ℂ) + 1) * ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℂ)).eval ((1 - z) / 2))
    (shiftedLegendre_succ_succ n)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast,
    Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X, eval_sub, eval_mul, eval_add,
    eval_natCast, eval_ofNat, eval_one, eval_X] at h
  linear_combination h

end Complex
