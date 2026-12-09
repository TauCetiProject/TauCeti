/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Differentiability of finite Dirichlet polynomials

`LSeries.differentiable_sum_term` states that a finite sum of Dirichlet terms is entire.
It supplies the correction to a holomorphic continuation after finitely many coefficient changes.
`LSeries.hasDerivAt_sum_term_vertical` differentiates the same polynomial along a vertical line.
`LSeries.logMul_iterate_apply` evaluates the iterated logarithmic weighting `LSeries.logMul^[m]`,
whose L-series is, up to sign, the `m`-th derivative.
-/

public section

namespace LSeries

/-- A finite Dirichlet polynomial is entire, including at `s = 0`. -/
theorem differentiable_sum_term (c : ℕ → ℂ) (S : Finset ℕ) :
    Differentiable ℂ (fun s ↦ ∑ n ∈ S, LSeries.term c s n) :=
  Differentiable.fun_sum fun n _ s ↦ (LSeries.hasDerivAt_term c n s).differentiableAt

open Complex in
/-- The derivative of a finite Dirichlet sum along `z + it` is `-I` times the sum with each
coefficient multiplied by the logarithm of its index. The index zero contributes nothing. -/
theorem hasDerivAt_sum_term_vertical (s : Finset ℕ) (f : ℕ → ℂ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ n ∈ s, term f (z + u * I) n)
      (-I * ∑ n ∈ s, term (logMul f) (z + t * I) n) t := by
  have hz : HasDerivAt (fun w : ℂ ↦ z + w * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add z
  have ht (n : ℕ) : HasDerivAt (fun u : ℝ ↦ term f (z + u * I) n)
      (-I * term (logMul f) (z + t * I) n) t := by
    simpa only [Function.comp_apply, mul_comm I, neg_mul] using
      (((hasDerivAt_term f n (z + t * I)).comp (t : ℂ) hz).comp_ofReal)
  simpa only [Finset.mul_sum, Finset.sum_fn] using
    HasDerivAt.sum (fun n (_ : n ∈ s) ↦ ht n)

/-- Evaluation of an iterated logarithmic weighting: the weight is the `m`-th power of
`Complex.log n`. -/
@[simp]
theorem logMul_iterate_apply (f : ℕ → ℂ) (m n : ℕ) :
    logMul^[m] f n = Complex.log n ^ m * f n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', logMul, ih]; ring

end LSeries
