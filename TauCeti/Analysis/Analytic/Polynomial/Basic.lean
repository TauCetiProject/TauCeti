/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Substituting analytic functions into polynomials and rational functions

For a polynomial `P` whose coefficients are multivariate polynomials, and a function `f`, the
expression `P (y, f y)` is obtained by evaluating the coefficients at `y` and the variable at
`f y`. This file shows that it is analytic when `f` is, so that such a relation, once satisfied
near one point of a preconnected set on which `f` is analytic, holds on the whole set.

* `AnalyticAt.eval_map_eval`: substituting analytic functions for the variables of the
  coefficients and for the main variable gives an analytic function.
* `AnalyticOnNhd.eval_map_eval`: substituting an analytic function into a polynomial with
  polynomial coefficients gives an analytic function.
* `AnalyticOnNhd.eval_map_eval_eq_zero_of_isPreconnected`: analytic continuation of a
  polynomial relation along a preconnected set.
* `AnalyticAt.ratFunc_eval`: substituting an analytic function into a rational function in one
  variable gives an analytic function away from the poles.
-/

public section

open Polynomial Set Topology

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ] {f : (σ → 𝕜) → 𝕜}
  {s : Set (σ → 𝕜)}

/-- Evaluating the coefficients of a polynomial with polynomial coefficients at an analytic function
`f` and its variable at an analytic function `g` gives an analytic function. For the two projections
this says that the value of the polynomial is jointly analytic in the parameters and the
variable. -/
theorem AnalyticAt.eval_map_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : E → σ → 𝕜} {g : E → 𝕜} {x : E} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (P : (MvPolynomial σ 𝕜)[X]) :
    AnalyticAt 𝕜 (fun y ↦ (P.map (MvPolynomial.eval (f y))).eval (g y)) x := by
  simp_rw [eval_map, eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 hf) (P.coeff i)).mul (hg.pow i)

/-- Substituting an analytic function into a polynomial with polynomial coefficients gives an
analytic function. -/
theorem AnalyticOnNhd.eval_map_eval (hf : AnalyticOnNhd 𝕜 f s) (P : (MvPolynomial σ 𝕜)[X]) :
    AnalyticOnNhd 𝕜 (fun y ↦ (P.map (MvPolynomial.eval y)).eval (f y)) s :=
  fun y hy ↦ analyticAt_id.eval_map_eval (hf y hy) P

/-- **Analytic continuation of a polynomial relation.** If `f` is analytic on a preconnected set
`s` and satisfies the relation `P (y, f y) = 0` near one point of `s`, it satisfies this relation
at every point of `s`. -/
theorem AnalyticOnNhd.eval_map_eval_eq_zero_of_isPreconnected (hf : AnalyticOnNhd 𝕜 f s)
    (hs : IsPreconnected s) {P : (MvPolynomial σ 𝕜)[X]} {x : σ → 𝕜} (hx : x ∈ s)
    (hP : ∀ᶠ y in 𝓝 x, (P.map (MvPolynomial.eval y)).eval (f y) = 0) :
    ∀ y ∈ s, (P.map (MvPolynomial.eval y)).eval (f y) = 0 :=
  fun _ hy ↦ (hf.eval_map_eval P).eqOn_zero_of_preconnected_of_eventuallyEq_zero hs hx hP hy

/-- If `φ` is analytic at `z` and the denominator of the rational function `p` does not vanish at
`φ z`, then `p ∘ φ` is analytic at `z`. -/
theorem AnalyticAt.ratFunc_eval {K E : Type*} [Field K] [Algebra K 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {φ : E → 𝕜} {z : E} (hφ : AnalyticAt 𝕜 φ z) {p : RatFunc K}
    (hp : aeval (φ z) p.denom ≠ 0) :
    AnalyticAt 𝕜 (fun w ↦ p.eval (algebraMap K 𝕜) (φ w)) z := by
  simp only [RatFunc.eval_algebraMap_eq_div]
  exact (hφ.aeval_polynomial p.num).fun_div (hφ.aeval_polynomial p.denom) hp
