/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Fourier

import TauCeti.Analysis.SpecialFunctions.Trigonometric.JordanCosineSum

/-!
# Parseval's identity over a range of coefficients

Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage` sums the squared norms of the
coefficients over the support of a complex polynomial. This file gives the same identity for a
sum over `range N`, for every `N` above which all coefficients vanish. It also gives the lower
bound of the Fourier step of Roth's theorem on arithmetic progressions: multiplication by the
polynomials `∑ k < L, X ^ (k d)` with `1 ≤ d ≤ 4 L - 1` multiplies the circle average of
`‖p z‖ ^ 2`, summed over `d`, by at least `L ^ 2 / 4`.

## Main statements

* `Polynomial.sum_range_sq_norm_coeff_eq_circleAverage`: if `p.coeff i = 0` for every `N ≤ i`,
  then `∑ i < N, ‖p.coeff i‖ ^ 2` is the circle average of `‖p z‖ ^ 2` over the unit circle.
* `Polynomial.sq_div_four_mul_circleAverage_le_sum_circleAverage`: for every `L`,
  `L ^ 2 / 4` times the circle average of `‖p z‖ ^ 2` is at most the sum over `1 ≤ d ≤ 4 L - 1`
  of the circle averages of `‖(p * ∑ k < L, X ^ (k d)) z‖ ^ 2`.
-/

public section

open Finset

namespace Polynomial

/-- Parseval's identity over `range N`: if every coefficient of index at least `N` vanishes, the
sum of `‖p.coeff i‖ ^ 2` over `i < N` is the average of `‖p.eval z‖ ^ 2` over the unit circle. -/
theorem sum_range_sq_norm_coeff_eq_circleAverage (p : ℂ[X]) {N : ℕ}
    (hp : ∀ i, N ≤ i → p.coeff i = 0) :
    ∑ i ∈ range N, ‖p.coeff i‖ ^ 2 = Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  rw [← sum_sq_norm_coeff_eq_circleAverage]
  refine (sum_subset (fun i hi ↦ mem_range.2 ?_) fun i _ hi ↦ ?_).symm
  · by_contra h
    exact mem_support_iff.1 hi (hp i (not_lt.1 h))
  · rw [notMem_support_iff.1 hi, norm_zero, sq, mul_zero]

/-- For every `L`, `L ^ 2 / 4` times the average of `‖p.eval z‖ ^ 2` over the unit circle is at
most the sum over `1 ≤ d ≤ 4 L - 1` of the averages of `‖(p * ∑ k < L, X ^ (k * d)).eval z‖ ^ 2`.
At every point of the circle one of the factors `∑ k < L, z ^ (k * d)` has norm at least
`L / 2`. -/
theorem sq_div_four_mul_circleAverage_le_sum_circleAverage (p : ℂ[X]) (L : ℕ) :
    (L : ℝ) ^ 2 / 4 * Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 ≤
      ∑ i ∈ range (4 * L - 1), Real.circleAverage
        (fun z ↦ ‖(p * ∑ k ∈ range L, X ^ (k * (i + 1))).eval z‖ ^ 2) 0 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  set G : ℕ → ℂ[X] := fun d ↦ ∑ k ∈ range L, X ^ (k * d) with hG
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 1 :=
    fun g hg ↦ hg.continuousOn.circleIntegrable'
  rw [← Real.circleAverage_fun_sum (f := fun i z ↦ ‖(p * G (i + 1)).eval z‖ ^ 2)
    fun i _ ↦ hint _ ((p * G (i + 1)).continuous.norm.pow 2), ← smul_eq_mul,
    ← Real.circleAverage_fun_smul]
  refine Real.circleAverage_mono (hint _ (by have := p.continuous; fun_prop))
    (hint _ (continuous_finsetSum _ fun i _ ↦ ((p * G (i + 1)).continuous.norm.pow 2)))
    fun z hz ↦ ?_
  have hz' : ‖z‖ = 1 := by simpa using hz
  obtain ⟨d, hd0, hd4, hdz⟩ := Complex.exists_div_two_le_norm_sum_range_pow_mul hz' hL
  have hGd : (L : ℝ) ^ 2 / 4 ≤ ‖(G d).eval z‖ ^ 2 := by
    simp only [hG, eval_finsetSum, eval_pow, eval_X]
    calc (L : ℝ) ^ 2 / 4 = (L / 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hdz 2
  calc ((L : ℝ) ^ 2 / 4) • ‖p.eval z‖ ^ 2 ≤ ‖(p * G (d - 1 + 1)).eval z‖ ^ 2 := by
        rw [Nat.sub_add_cancel hd0, eval_mul, norm_mul, mul_pow, smul_eq_mul, mul_comm]
        gcongr
    _ ≤ _ := single_le_sum (f := fun i ↦ ‖(p * G (i + 1)).eval z‖ ^ 2)
        (fun i _ ↦ by positivity) (mem_range.2 (by omega))

end Polynomial
