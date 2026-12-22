/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Fourier
import TauCeti.Analysis.Complex.Circle.DirichletPowSum

/-!
# Circle averages of products with power sums

For `0 < L`, at each point `z` of the unit circle one of the sums `∑ k < L, z ^ (k d)` with
`1 ≤ d ≤ 4 L - 1` has norm at least `L / 2` (`Complex.exists_div_two_le_norm_sum_range_pow_mul`).
So the circle average of `‖p z‖ ^ 2`, times `L ^ 2 / 4`, is at most the sum over these `d` of the
circle averages of the squared norms of the products `p * ∑ k < L, X ^ (k d)`.

## Main statements

* `Polynomial.sq_div_four_mul_circleAverage_le_sum_circleAverage`: the lower bound of the sum of
  the circle averages of the products `p * ∑ k < L, X ^ (k d)`.
-/

public section

open Finset

namespace Polynomial

/-- For every `L`, `L ^ 2 / 4` times the average of `‖p.eval z‖ ^ 2` over the unit circle is at
most the sum over `1 ≤ d ≤ 4 L - 1` of the averages of `‖(p * ∑ k < L, X ^ (k * d)).eval z‖ ^ 2`.
For `0 < L`, at every point of the circle one of the factors `∑ k < L, z ^ (k * d)` has norm at
least `L / 2`; for `L = 0` both sides are `0`. -/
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
