/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Polynomials with prescribed values as combinations

Over an infinite integral domain, a polynomial `Q` whose value at every `t` is
`∑_{i ∈ s} c_i P_i(t)` for a finite set `s` is the combination `∑_{i ∈ s} c_i • P_i`, so its
coefficient of degree `h` is `∑_{i ∈ s} c_i [t^h] P_i`. With the weights `c_y = b_y / P_y(1)` over
an infinite field: if `Q` has vanishing coefficient of degree `h`, the terms
`b_y [t^h] P_y / P_y(1)` add up to zero.

This last statement is the polynomial comparison at the end of the vanishing case of the Woods Hole
fixed point formula for two maps `u, c : W → Y`: `y` runs over the points with `u y = c y`,
`P_y(t)` is a scalar multiple of `det(1 - t A_y)` for the induced tangent map `A_y`, and the
conclusion is that the local terms `b_y [t^h] P_y / P_y(1)` sum to zero.

## Main statements

* `Polynomial.eq_sum_smul_of_eval_eq`, `Polynomial.coeff_eq_sum_mul_coeff_of_eval_eq`.
* `Polynomial.finsum_mem_mul_coeff_div_eval_one_eq_zero`.

## References

Adapted from the end of the proof of `New.Variety.ellAdicCohom.woods_hole` and from
`New.Variety.polynomial_eq_sum_div_eval_one_smul` in `src/Lib/Cohomology/WoodsHole.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace Polynomial

section Domain

variable {R ι : Type*} [CommRing R] [IsDomain R] [Infinite R]

/-- A polynomial over an infinite integral domain whose values are those of `∑_{i ∈ s} c_i P_i(t)`
is the combination `∑_{i ∈ s} c_i • P_i`. -/
theorem eq_sum_smul_of_eval_eq (s : Finset ι) (c : ι → R) (P : ι → R[X]) {Q : R[X]}
    (hQ : ∀ t, Q.eval t = ∑ i ∈ s, c i * (P i).eval t) : Q = ∑ i ∈ s, c i • P i := by
  refine Polynomial.funext fun t ↦ ?_
  rw [hQ, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_C_mul, eval_mul, eval_C]

/-- A polynomial over an infinite integral domain whose values are those of `∑_{i ∈ s} c_i P_i(t)`
has coefficient of degree `h` equal to `∑_{i ∈ s} c_i [t^h] P_i`. -/
theorem coeff_eq_sum_mul_coeff_of_eval_eq (s : Finset ι) (c : ι → R) (P : ι → R[X]) {Q : R[X]}
    (hQ : ∀ t, Q.eval t = ∑ i ∈ s, c i * (P i).eval t) (h : ℕ) :
    Q.coeff h = ∑ i ∈ s, c i * (P i).coeff h := by
  rw [eq_sum_smul_of_eval_eq s c P hQ, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_C_mul, coeff_C_mul]

end Domain

/-- **Polynomial step of Woods Hole.** Over an infinite field, if `Q` has vanishing coefficient of
degree `h` and its value at every `t` is `∑_{y ∈ S} b_y P_y(t) / P_y(1)` with `S` finite, then
`∑_{y ∈ S} b_y [t^h] P_y / P_y(1) = 0`. -/
theorem finsum_mem_mul_coeff_div_eval_one_eq_zero {k σ : Type*} [Field k] [Infinite k]
    {S : Set σ} (hS : S.Finite) (b : σ → k) (P : σ → k[X]) {h : ℕ} {Q : k[X]} (hQh : Q.coeff h = 0)
    (hQ : ∀ t, Q.eval t = ∑ᶠ y ∈ S, b y * (P y).eval t / (P y).eval 1) :
    ∑ᶠ y ∈ S, b y * (P y).coeff h / (P y).eval 1 = 0 := by
  have hQ' (t : k) : Q.eval t = ∑ y ∈ hS.toFinset, b y / (P y).eval 1 * (P y).eval t := by
    rw [hQ, finsum_mem_eq_finite_toFinset_sum _ hS]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [coeff_eq_sum_mul_coeff_of_eval_eq _ _ P hQ' h] at hQh
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, ← hQh]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

end Polynomial
