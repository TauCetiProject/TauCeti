/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Derivatives of finite Dirichlet polynomials and logarithmic weightings

This file extends `Mathlib.NumberTheory.LSeries.Deriv` with derivative formulas for finite
Dirichlet polynomials and evaluation identities for the iterated logarithmic weighting
`LSeries.logMul^[m]`.

## Main results

* `LSeries.hasDerivAt_sum_term`: the complex derivative of a finite Dirichlet polynomial is minus
  the finite Dirichlet polynomial with logarithmically weighted coefficients.
* `LSeries.differentiable_sum_term`: a finite sum of Dirichlet terms is entire, supplying the
  holomorphic correction after finitely many coefficient changes.
* `LSeries.hasDerivAt_sum_term_vertical`: the derivative of a finite Dirichlet polynomial along a
  vertical line `z + it`.
* `LSeries.logMul_iterate_apply` and `LSeries.term_logMul_iterate`: evaluation of the iterated
  logarithmic weighting `LSeries.logMul^[m]` on coefficients and on Dirichlet terms.
-/

public section

namespace LSeries

/-! ### Finite Dirichlet polynomials -/

/-- The complex derivative of a finite Dirichlet polynomial is minus the finite Dirichlet
polynomial with logarithmically weighted coefficients. -/
theorem hasDerivAt_sum_term (f : ℕ → ℂ) (S : Finset ℕ) (s : ℂ) :
    HasDerivAt (fun z ↦ ∑ n ∈ S, term f z n) (-∑ n ∈ S, term (logMul f) s n) s := by
  simpa only [Finset.sum_neg_distrib] using HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_term f n s

/-- A finite Dirichlet polynomial is entire, including at `s = 0`. -/
theorem differentiable_sum_term (f : ℕ → ℂ) (S : Finset ℕ) :
    Differentiable ℂ (fun s ↦ ∑ n ∈ S, term f s n) :=
  fun s ↦ (hasDerivAt_sum_term f S s).differentiableAt

open Complex in
/-- The derivative of a finite Dirichlet sum along `z + it` is `-I` times the sum with each
coefficient multiplied by the logarithm of its index. The index zero contributes nothing. -/
theorem hasDerivAt_sum_term_vertical (f : ℕ → ℂ) (S : Finset ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ n ∈ S, term f (z + u * I) n)
      (-I * ∑ n ∈ S, term (logMul f) (z + t * I) n) t := by
  have hz : HasDerivAt (fun w : ℂ ↦ z + w * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add z
  simpa only [Function.comp_apply, mul_comm I, neg_mul] using
    ((hasDerivAt_sum_term f S (z + t * I)).comp (t : ℂ) hz).comp_ofReal

/-! ### Iterated logarithmic weightings -/

/-- Evaluation of an iterated logarithmic weighting: the weight is the `m`-th power of
`Complex.log n`. -/
@[simp]
theorem logMul_iterate_apply (f : ℕ → ℂ) (m n : ℕ) :
    logMul^[m] f n = Complex.log n ^ m * f n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', logMul, ih]; ring

/-- The Dirichlet term of an iterated logarithmic weighting is weighted by
`Complex.log n ^ m`. -/
@[simp]
theorem term_logMul_iterate (f : ℕ → ℂ) (s : ℂ) (m n : ℕ) :
    term (logMul^[m] f) s n = Complex.log n ^ m * term f s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [term_of_ne_zero hn, mul_div_assoc]

end LSeries
