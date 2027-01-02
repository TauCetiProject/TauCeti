/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate

/-!
# Sampling polynomial derivatives on a ball

`TauCeti.exists_norm_iteratedFDeriv_le_mul_of_mem_polynomialsDegLE` rescales a sampling estimate
on the unit ball to control derivatives of bounded-degree polynomials from nearby samples.
-/

public section

open Metric

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Suppose the samples `x j` come within `ε σ` of every point in the closed ball of radius
`σ > 0` around `c`. If a polynomial of total degree at most `ℓ` is bounded in norm by `m` at
the samples with `dist (x j) c ≤ 2 σ`, its `n`-th derivative has norm at most `K σ⁻ⁿ m` whenever
`dist z c ≤ R * σ`. The constants `ε` and `K` may depend on the dimension, `ℓ`, `n` and `R`. -/
theorem exists_norm_iteratedFDeriv_le_mul_of_mem_polynomialsDegLE (ℓ n : ℕ) (R : ℝ) :
    ∃ ε > 0, ∃ K : NNReal, ∀ {κ : Type*} (x : κ → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι)
      {σ : ℝ}, 0 < σ → (∀ w ∈ closedBall c σ, ∃ j, dist w (x j) ≤ ε * σ) →
      ∀ z ∈ closedBall c (R * σ), ∀ f ∈ polynomialsDegLE ι ℓ, ∀ m,
        (∀ j, dist (x j) c ≤ 2 * σ → ‖f (x j)‖ ≤ m) →
          ‖iteratedFDeriv ℝ n f z‖ ≤ K * (σ ^ n)⁻¹ * m := by
  obtain ⟨ε, hε, K, hK⟩ := exists_norm_iteratedFDeriv_le_mul_of_forall_exists_dist_le
    (V := polynomialsDegLE ι ℓ) (fun _ ↦ analyticOnNhd_of_mem_polynomialsDegLE) n
    (S := closedBall 0 1) (T := closedBall 0 R)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ isBounded_closedBall
  refine ⟨min 1 ε, by positivity, K, fun x c σ hσ hx z hz f hf m hm ↦ ?_⟩
  -- Rescale the ball of radius `σ` around `c` to the unit ball.
  set q : EuclideanSpace ℝ ι → ℝ := fun y ↦ f (σ • y + c)
  have hq : q ∈ polynomialsDegLE ι ℓ := comp_affineMap_mem_polynomialsDegLE hf
    (σ • AffineMap.id ℝ (EuclideanSpace ℝ ι) + AffineMap.const ℝ _ c)
  have hscale (y : EuclideanSpace ℝ ι) : σ • σ⁻¹ • (y - c) + c = y := by
    rw [smul_inv_smul₀ hσ.ne', sub_add_cancel]
  have hnorm (y : EuclideanSpace ℝ ι) : ‖σ⁻¹ • (y - c)‖ = σ⁻¹ * dist y c := by
    rw [norm_smul_of_nonneg (by positivity), dist_eq_norm]
  have hsample : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ ι) 1, ∃ y, dist w y ≤ ε ∧ ‖q y‖ ≤ m := by
    intro w hw
    have hw' : dist (σ • w + c) c ≤ σ := by
      rw [dist_add_self_left, norm_smul_of_nonneg hσ.le]
      exact mul_le_of_le_one_right hσ.le (mem_closedBall_zero_iff.1 hw)
    obtain ⟨j, hj⟩ := hx _ (mem_closedBall.2 hw')
    refine ⟨σ⁻¹ • (x j - c), ?_, ?_⟩
    · have hdist : dist (σ • w + c) (x j) = σ * dist w (σ⁻¹ • (x j - c)) := by
        rw [← hscale (x j), dist_add_right, dist_smul₀, Real.norm_of_nonneg hσ.le, hscale]
      rw [hdist, mul_comm] at hj
      exact (le_of_mul_le_mul_right hj hσ).trans (min_le_right _ _)
    · simp only [q, hscale]
      refine hm j ?_
      have := mul_le_of_le_one_left hσ.le (min_le_left 1 ε)
      linarith [dist_triangle_left (x j) c (σ • w + c)]
  have hz' : σ⁻¹ • (z - c) ∈ closedBall (0 : EuclideanSpace ℝ ι) R := by
    rw [mem_closedBall_zero_iff, hnorm, inv_mul_le_iff₀ hσ, mul_comm]
    exact hz
  have hbound := hK q hq m hsample _ hz'
  have hderiv : iteratedFDeriv ℝ n q (σ⁻¹ • (z - c)) = σ ^ n • iteratedFDeriv ℝ n f z := by
    rw [iteratedFDeriv_comp_const_smul_apply (fun y ↦ f (y + c)), iteratedFDeriv_comp_add_right,
      hscale]
  rw [hderiv, norm_smul_of_nonneg (by positivity)] at hbound
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hbound

end TauCeti
