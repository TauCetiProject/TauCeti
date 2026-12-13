/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.Integral

/-!
# Interpolatory quadrature of derivatives and of the first inexact power

Let `ℓᵢ`, `i ∈ s`, be the Lagrange basis polynomials of nodes `v i` distinct on `s`. The
interpolatory quadrature rule with weights `∫ x in a..b, ℓᵢ x` is exact on polynomials of degree
`< #s` (`Lagrange.integral_eval_eq_sum_mul_integral_basis`). This file records two consequences.

## Main statements

* `Lagrange.sum_eval_derivative_mul_integral_basis`: if `deg p' < #s`, the rule applied to `p'`
  gives `p b - p a`.
* `Lagrange.sum_pow_card_mul_integral_basis`: the rule applied to `x ^ #s` gives
  `∫ x in a..b, x ^ #s - ∫ x in a..b, ω x`, where `ω = Lagrange.nodal s v` is the node polynomial.
* `Lagrange.eval_nodal_nonneg_of_forall_le`: the node polynomial is nonnegative at and above all
  the nodes; `Lagrange.eval_nodal_range_nonneg` is the case of the nodes `0, ..., k - 1`.
-/

public section

open Finset Polynomial

namespace Lagrange

section Order

variable {R ι : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {s : Finset ι} {v : ι → R}
  {c : R}

/-- At a point `c` at or above all the nodes, the nodal polynomial `∏ i ∈ s, (X - v i)` is
nonnegative. -/
theorem eval_nodal_nonneg_of_forall_le (hc : ∀ i ∈ s, v i ≤ c) : 0 ≤ (nodal s v).eval c := by
  rw [eval_nodal]
  exact prod_nonneg fun i hi ↦ sub_nonneg.2 (hc i hi)

end Order

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

/-- If the derivative of a real polynomial `p` has degree `< #s`, the interpolatory quadrature
rule of the nodes `v i`, `i ∈ s`, distinct on `s`, applied to `p'` over `[a, b]` gives
`p b - p a`. -/
theorem sum_eval_derivative_mul_integral_basis (hvs : Set.InjOn v s) {p : ℝ[X]}
    (hp : (derivative p).degree < #s) (a b : ℝ) :
    ∑ i ∈ s, (derivative p).eval (v i) * ∫ x in a..b, (Lagrange.basis s v i).eval x =
      p.eval b - p.eval a := by
  rw [← integral_eval_eq_sum_mul_integral_basis hvs hp,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Polynomial.hasDerivAt p x)
      ((Polynomial.continuous _).intervalIntegrable _ _)]

/-- The interpolatory quadrature rule of the nodes `v i`, `i ∈ s`, distinct on `s`, applied to
`x ^ #s` over `[a, b]`, gives the integral of `x ^ #s` minus the integral of the node polynomial
`Lagrange.nodal s v`. -/
theorem sum_pow_card_mul_integral_basis (hvs : Set.InjOn v s) (a b : ℝ) :
    ∑ i ∈ s, v i ^ #s * ∫ x in a..b, (Lagrange.basis s v i).eval x =
      (∫ x in a..b, x ^ #s) - ∫ x in a..b, (nodal s v).eval x := by
  -- `X ^ #s - nodal s v` has degree `< #s` and takes the values `v i ^ #s` at the nodes
  have hdeg : ((X : ℝ[X]) ^ #s).degree = (nodal s v).degree := by
    rw [degree_X_pow, degree_nodal]
  have hR : ((X : ℝ[X]) ^ #s - nodal s v).degree < #s := by
    simpa [degree_X_pow] using degree_sub_lt_left hdeg (pow_ne_zero _ X_ne_zero)
      (by rw [leadingCoeff_X_pow, nodal_monic.leadingCoeff])
  have hexact := integral_eval_eq_sum_mul_integral_basis hvs hR a b
  simp only [eval_sub, eval_pow, eval_X] at hexact
  rw [← intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow _)
    ((Polynomial.continuous _).intervalIntegrable _ _), hexact]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [eval_nodal_at_node hi, sub_zero]

/-- The node polynomial `∏ i < k, (X - i)` of the nodes `0, ..., k - 1` is nonnegative at each
`x ≥ k - 1`. -/
theorem eval_nodal_range_nonneg {k : ℕ} {x : ℝ} (hx : (k : ℝ) - 1 ≤ x) :
    0 ≤ (nodal (range k) (fun i : ℕ ↦ (i : ℝ))).eval x :=
  eval_nodal_nonneg_of_forall_le fun i hi ↦ by
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hi
    linarith

end Lagrange
