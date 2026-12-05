/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Integrals of real polynomials

The integral of a real polynomial `p` over an interval `[a, b]` is computed termwise from its
coefficients: `∫ x in a..b, p.eval x = ∑ᵢ pᵢ (b ^ (i + 1) - a ^ (i + 1)) / (i + 1)`.

It is also computed from the values of `p` at nodes `v i`, `i ∈ s`, distinct on `s`, when
`deg p < #s`: since `p` is its own Lagrange interpolant, its integral is
`∑ i ∈ s, p (v i) ∫ x in a..b, ℓᵢ x`, with `ℓᵢ` the Lagrange basis polynomials. This is the
exactness of interpolatory quadrature rules on polynomials of degree `< #s`.

## Main results

* `Polynomial.integral_eval_eq_sum`: the integral of `p.eval` in terms of the coefficients of `p`.
* `Polynomial.integral_eval_mul_eval_derivative`: the integral of a polynomial times its derivative.
* `Polynomial.integral_eval_mul_eval_iterate_derivative`: iterated integration by parts when the
  boundary terms vanish.
* `Lagrange.integral_eval_eq_sum_mul_integral_basis`: the integral of `p.eval` in terms of the
  values of `p` at the nodes and the integrals of the Lagrange basis polynomials.

The identity `Polynomial.integral_eval_mul_eval_derivative` is adapted from
`integral_eval_mul_derivative` in `NASC/TimeDependentGalerkin/DiscontinuousTime.lean` of
`https://github.com/bjbraams/lean-NASC`.
-/

public section

open Finset

namespace Polynomial

/-- The integral of a real polynomial over `[a, b]`, in terms of its coefficients. -/
theorem integral_eval_eq_sum (p : ℝ[X]) (a b : ℝ) :
    ∫ x in a..b, p.eval x =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i * ((b ^ (i + 1) - a ^ (i + 1)) / (i + 1)) := by
  simp_rw [eval_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    ((continuous_pow i).const_mul _).intervalIntegrable _ _]
  exact sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul, integral_pow]

/-- `∫ₐᵇ W W' = (W(b)² - W(a)²) / 2` for a real polynomial `W`. -/
theorem integral_eval_mul_eval_derivative (W : ℝ[X]) (a b : ℝ) :
    ∫ t in a..b, W.eval t * W.derivative.eval t = (W.eval b ^ 2 - W.eval a ^ 2) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ W.eval t ^ 2 / 2)
    (fun x _ ↦ by convert ((W.hasDerivAt x).pow 2).div_const 2 using 1; ring)
    ((by fun_prop : Continuous fun t ↦ W.eval t * W.derivative.eval t).intervalIntegrable a b)]
  ring

/-- **Iterated integration by parts for polynomials.** If `w` and its derivatives of order `< k`
vanish at `a` and at `b`, then `∫ₐᵇ p · w⁽ᵏ⁾ = (-1)ᵏ ∫ₐᵇ p⁽ᵏ⁾ · w` for every real polynomial `p`. -/
theorem integral_eval_mul_eval_iterate_derivative {a b : ℝ} (p w : ℝ[X]) {k : ℕ}
    (ha : ∀ j < k, (derivative^[j] w).eval a = 0) (hb : ∀ j < k, (derivative^[j] w).eval b = 0) :
    ∫ x in a..b, p.eval x * (derivative^[k] w).eval x =
      (-1) ^ k * ∫ x in a..b, (derivative^[k] p).eval x * w.eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (fun x _ => Polynomial.hasDerivAt p x)
      (fun x _ => Polynomial.hasDerivAt (derivative^[k] w) x)
      ((Polynomial.continuous (derivative p)).intervalIntegrable _ _)
      ((Polynomial.continuous (derivative (derivative^[k] w))).intervalIntegrable _ _)
    rw [Function.iterate_succ_apply', hibp, ha k k.lt_succ_self, hb k k.lt_succ_self,
      ih _ (fun j hj => ha j (hj.trans k.lt_succ_self))
        (fun j hj => hb j (hj.trans k.lt_succ_self)),
      ← Function.iterate_succ_apply, pow_succ]
    ring

end Polynomial

namespace Lagrange

open Polynomial

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

/-- Interpolatory quadrature is exact on polynomials of degree `< #s`: for nodes `v` distinct on
`s`, the integral of such a real polynomial `p` over `[a, b]` is the sum over the nodes of
`p (v i)` times the integral of the Lagrange basis polynomial `ℓᵢ` over `[a, b]`. -/
theorem integral_eval_eq_sum_mul_integral_basis (hvs : Set.InjOn v s) {p : ℝ[X]}
    (hp : p.degree < #s) (a b : ℝ) :
    ∫ x in a..b, p.eval x = ∑ i ∈ s, p.eval (v i) * ∫ x in a..b, (Lagrange.basis s v i).eval x := by
  conv_lhs => rw [eq_interpolate hvs hp]
  simp_rw [interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    ((Polynomial.continuous _).const_mul _).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul]

end Lagrange
