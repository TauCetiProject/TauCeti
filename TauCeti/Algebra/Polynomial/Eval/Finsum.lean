/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Polynomials with prescribed values as combinations

Over an infinite field, a polynomial `Q` whose value at every `t` is
`∑_{y ∈ S} b_y P_y(t) / P_y(1)`, for a finite set `S`, is the combination
`∑_{y ∈ S} (b_y / P_y(1)) • P_y`. In particular, if the coefficient of degree `h` of `Q` vanishes,
the terms `b_y [t^h] P_y / P_y(1)` add up to zero.

This is the last step of the Woods Hole formula, vanishing half (ShortGRH,
CohomologyOfFunctorsOnTestRings §7.5), where the `P_y` are the tangent polynomials at the
coincidences `y` and `Q` comes from the Künneth formula.

## Main statements

* `Polynomial.eq_finsum_smul_of_eval_eq`.
* `Polynomial.finsum_mul_coeff_div_eval_one_eq_zero`.

## References

Adapted from the end of the proof of `New.Variety.ellAdicCohom.woods_hole` and from
`New.Variety.polynomial_eq_sum_div_eval_one_smul` in `src/Lib/Cohomology/WoodsHole.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace Polynomial

variable {k σ : Type*} [Field k] [Infinite k]

/-- A polynomial over an infinite field whose values are those of `∑_{y ∈ S} b_y P_y(t) / P_y(1)`
is that combination of the `P_y`. -/
theorem eq_finsum_smul_of_eval_eq {S : Set σ} (hS : S.Finite) (b : σ → k) (P : σ → k[X])
    (Q : k[X]) (hQ : ∀ t, Q.eval t = ∑ᶠ y ∈ S, b y * (P y).eval t / (P y).eval 1) :
    Q = ∑ y ∈ hS.toFinset, (b y / (P y).eval 1) • P y := by
  refine Polynomial.funext fun t ↦ ?_
  rw [hQ, finsum_mem_eq_finite_toFinset_sum _ hS, eval_finsetSum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_C_mul, eval_mul, eval_C]
  ring

/-- **Polynomial step of Woods Hole.** If `Q` has vanishing coefficient of degree `h` and its value
at every `t` is `∑_{y ∈ S} b_y P_y(t) / P_y(1)` with `S` finite, then
`∑_{y ∈ S} b_y [t^h] P_y / P_y(1) = 0`. -/
theorem finsum_mul_coeff_div_eval_one_eq_zero {S : Set σ} (hS : S.Finite) (b : σ → k)
    (P : σ → k[X]) {h : ℕ} (Q : k[X]) (hQh : Q.coeff h = 0)
    (hQ : ∀ t, Q.eval t = ∑ᶠ y ∈ S, b y * (P y).eval t / (P y).eval 1) :
    ∑ᶠ y ∈ S, b y * (P y).coeff h / (P y).eval 1 = 0 := by
  rw [eq_finsum_smul_of_eval_eq hS b P Q hQ, finsetSum_coeff] at hQh
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, ← hQh]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_C_mul, coeff_C_mul]
  ring

end Polynomial
