/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Power sums and logarithms of products of linear factors

For finitely many complex numbers `z j` in the open unit disc,

`∑_{k ≥ 1} (∑ j, z j ^ k) / k = ∑ j, -log (1 - z j)`,

so the exponential of the left side is `∏ j (1 - z j)⁻¹`. This is the logarithm of an Euler factor
in terms of the power sums of its roots. Conversely, if the series of power sums on the left
converges absolutely, then every `z j` lies in the open unit disc. There may be cancellation within
a power sum, so this is not a comparison of terms.

## Main results

* `Complex.hasSum_sum_pow_div_neg_log`: the expansion.
* `Complex.norm_lt_one_of_summable_sum_pow_div`: absolute convergence of the series of power sums
  forces `‖z j‖ < 1` for every `j`.
* `Complex.summable_sum_pow_div_iff`: both together.
-/

public section

open Metric Set

namespace Complex

variable {ι : Type*} [Fintype ι] {z : ι → ℂ}

/-- The power sums of numbers in the open unit disc, divided by their exponents, add up to the sum
of the logarithms `-log (1 - z j)`. -/
theorem hasSum_sum_pow_div_neg_log (hz : ∀ j, ‖z j‖ < 1) :
    HasSum (fun k : ℕ ↦ (∑ j, z j ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)) (∑ j, -log (1 - z j)) := by
  refine (hasSum_sum fun j _ ↦ hasSum_taylorSeries_neg_log' (hz j)).congr_fun fun k ↦ ?_
  rw [Finset.sum_div, Nat.cast_add_one]

/-- The exponential of the sum of the logarithms `-log (1 - z j)` is the product of the inverses
of the factors `1 - z j`. -/
theorem exp_sum_neg_log_one_sub (hz : ∀ j, ‖z j‖ < 1) :
    exp (∑ j, -log (1 - z j)) = (∏ j, (1 - z j))⁻¹ := by
  rw [exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [exp_neg, exp_log (sub_ne_zero.2 fun h ↦ ?_)]
  simpa [← h] using hz j

/-- If the power sums `∑ j, z j ^ k`, divided by `k`, form an absolutely convergent series, then
every `z j` lies in the open unit disc. -/
theorem norm_lt_one_of_summable_sum_pow_div
    (h : Summable fun k : ℕ ↦ (∑ j, z j ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)) (j : ι) : ‖z j‖ < 1 := by
  -- On the closed unit disc `f t = ∑ k, (∑ j, z j ^ k) t ^ k / k` converges uniformly, and
  -- `exp (f t) * ∏ j (1 - z j t) = 1` there. So no `1 / z j` lies in the closed disc.
  set f : ℂ → ℂ := fun t ↦ ∑' k : ℕ, (∑ j, z j ^ (k + 1)) / ((k + 1 : ℕ) : ℂ) * t ^ (k + 1)
  set g : ℂ → ℂ := fun t ↦ exp (f t) * ∏ j, (1 - z j * t)
  have hle (k : ℕ) (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) 1) :
      ‖(∑ j, z j ^ (k + 1)) / ((k + 1 : ℕ) : ℂ) * t ^ (k + 1)‖ ≤
        ‖(∑ j, z j ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ht))
  have hfc : ContinuousOn f (closedBall 0 1) :=
    continuousOn_tsum (fun k ↦ by fun_prop) h.norm hle
  have hfd : DifferentiableOn ℂ f (ball 0 1) :=
    differentiableOn_tsum_of_summable_norm h.norm (fun k ↦ by fun_prop) isOpen_ball
      fun k t ht ↦ hle k t (ball_subset_closedBall ht)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hfd.cexp.mul (by fun_prop)
  have hgc : ContinuousOn g (closedBall 0 1) := hfc.cexp.mul (by fun_prop)
  -- near `0` the identity is the expansion of the logarithm
  have hnear : g =ᶠ[nhds 0] fun _ ↦ 1 := by
    have hsmall : ∀ᶠ t : ℂ in nhds 0, ∀ j, ‖z j * t‖ < 1 := by
      refine Filter.eventually_all.2 fun j ↦ ?_
      have hc : Continuous fun t : ℂ ↦ ‖z j * t‖ := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [hsmall] with t ht
    have hft : f t = ∑ j, -log (1 - z j * t) := by
      rw [← (hasSum_sum_pow_div_neg_log ht).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp_rw [mul_pow, ← Finset.sum_mul, div_mul_eq_mul_div]
    have hne : ∏ j, (1 - z j * t) ≠ 0 := fun h0 ↦ by
      have := exp_sum_neg_log_one_sub ht
      rw [h0, inv_zero] at this
      exact exp_ne_zero _ this
    simp only [g, hft, exp_sum_neg_log_one_sub ht, inv_mul_cancel₀ hne]
  have hball : EqOn g (fun _ ↦ 1) (ball 0 1) :=
    (hgd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) hnear
  have hclosed : EqOn g (fun _ ↦ 1) (closedBall 0 1) :=
    hball.of_subset_closure hgc continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge
  by_contra! hj
  have hz0 : z j ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hj)
  have h1 := hclosed (x := (z j)⁻¹) (by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hj)
  rw [show g (z j)⁻¹ = 0 from mul_eq_zero_of_right _
    (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz0]))] at h1
  exact zero_ne_one h1

/-- The series of the power sums `∑ j, z j ^ k`, divided by `k`, converges absolutely exactly when
every `z j` lies in the open unit disc. -/
theorem summable_sum_pow_div_iff :
    (Summable fun k : ℕ ↦ (∑ j, z j ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)) ↔ ∀ j, ‖z j‖ < 1 :=
  ⟨norm_lt_one_of_summable_sum_pow_div, fun h ↦ (hasSum_sum_pow_div_neg_log h).summable⟩

end Complex
