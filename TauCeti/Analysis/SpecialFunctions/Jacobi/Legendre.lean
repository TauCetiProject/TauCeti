/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues

/-!
# The Jacobi polynomials with parameters `0, 0` are the Legendre polynomials

The Jacobi polynomial `Pₙ^{(0,0)}` is the Legendre polynomial `Pₙ`. Mathlib has the Legendre
polynomials as the shifted Legendre polynomials `P*ₙ` on `[0, 1]`, with `Pₙ(x) = P*ₙ((1 - x)/2)`.
This file proves `Pₙ^{(0,0)}(x) = P*ₙ((1 - x)/2)` as an identity of real polynomials, by comparing
the Rodrigues formula of the Jacobi polynomials (`Polynomial.jacobi_rodrigues`) with that of the
shifted Legendre polynomials (`Polynomial.factorial_mul_shiftedLegendre_eq`).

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
  have hL : (C (1 / 2) * (1 - X) : ℝ[X]) = C (-(1 / 2)) * X + C (1 / 2) := by
    rw [map_neg]
    ring
  set F : ℝ[X] := X ^ n * (1 - X) ^ n
  have hF : derivative^[n] F = (n ! : ℝ[X]) * (shiftedLegendre n).map (Int.castRingHom ℝ) := by
    have h := congrArg (map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
    rw [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one] at h
    exact h.symm
  -- `(1 - t)ⁿ (1 + t)ⁿ = 4ⁿ F((1 - t)/2)`, the function differentiated in the Rodrigues formula
  have hfun : (fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) + 0) * (1 + t) ^ ((n : ℝ) + 0)) =
      fun t ↦ (C ((2 : ℝ) ^ n * 2 ^ n) * F.comp (C (-(1 / 2)) * X + C (1 / 2))).eval t := by
    funext t
    simp only [add_zero, Real.rpow_natCast, eval_mul, eval_C, eval_comp, eval_add, eval_X, F,
      eval_pow, eval_sub, eval_one]
    simp only [← mul_pow]
    congr 1
    ring
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono
    fun x hx ↦ ?_)
  rw [Set.mem_ofPred_eq, jacobi_rodrigues 0 0 n hx.1 hx.2, hfun, Polynomial.iteratedDeriv]
  dsimp only
  rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_comp_C_mul_X_add_C, hF,
    eval_comp, hL]
  simp only [neg_zero, Real.rpow_zero, mul_one, eval_mul, eval_natCast, eval_add, eval_C, eval_X]
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2 : ((-1 : ℝ) ^ n * (-(1 / 2)) ^ n) * 2 ^ n = 1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  generalize ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval (-(1 / 2) * x + 1 / 2) = P
  field_simp
  linear_combination P * h2

end Polynomial
