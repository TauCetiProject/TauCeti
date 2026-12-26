/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Gaussian sums over separated points

Let `V` be a finite-dimensional real inner product space of dimension `d`, let `r > 0`, and let the
points `v i` have mutual distances at least `r`. Then `∑ᵢ exp (-b ‖v i‖²)` converges for `b > 0`
and is at most `exp (b r² / 4) (2π / b) ^ (d / 2) / vol (B(0, r/2))`.

The balls of radius `r/2` around the points are disjoint, and on the ball around `v` the Gaussian
`exp (-(b/2) ‖x‖²)` is at least `exp (-b r² / 4) exp (-b ‖v‖²)`, since
`‖x‖² ≤ 2 ‖v‖² + r² / 2`. So the sum, times the volume of a ball, is at most `exp (b r² / 4)` times
the integral of `exp (-(b/2) ‖x‖²)` (`GaussianFourier.integral_rexp_neg_mul_sq_norm`).
-/

public section

open MeasureTheory Metric Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type*}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The bound for one point: on the ball of radius `r/2` around `v`,
`exp (-b ‖v‖²) ≤ exp (b r² / 4) exp (-(b/2) ‖x‖²)`. -/
private theorem exp_neg_mul_norm_sq_le {b r : ℝ} (hb : 0 < b) {v x : V} (hx : x ∈ ball v (r / 2)) :
    rexp (-b * ‖v‖ ^ 2) ≤ rexp (b * r ^ 2 / 4) * rexp (-(b / 2) * ‖x‖ ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hx' : ‖x‖ < ‖v‖ + r / 2 := by
    have := norm_le_norm_add_norm_sub' x v
    rw [mem_ball, dist_eq_norm] at hx
    linarith
  have h₂ : ‖x‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + r ^ 2 / 2 := by
    nlinarith [norm_nonneg x, norm_nonneg v, sq_nonneg (‖v‖ - r / 2)]
  nlinarith

/-- **Gaussian sums over separated points**: if `r > 0`, the points `v i` of a finite-dimensional
real inner product space have mutual distances at least `r`, and `b > 0`, then
`∑ᵢ exp (-b ‖v i‖²)` converges and is at most `exp (b r² / 4) (2π / b) ^ (d / 2) / vol (B(0, r/2))`,
with `d` the dimension. -/
theorem summable_exp_neg_mul_norm_sq_and_tsum_le_of_separated {v : ι → V} {r : ℝ} (hr : 0 < r)
    (hv : Pairwise fun i j ↦ r ≤ dist (v i) (v j)) {b : ℝ} (hb : 0 < b) :
    Summable (fun i ↦ rexp (-b * ‖v i‖ ^ 2)) ∧
      ∑' i, rexp (-b * ‖v i‖ ^ 2) ≤ rexp (b * r ^ 2 / 4) *
        (π / (b / 2)) ^ (Module.finrank ℝ V / 2 : ℝ) / volume.real (ball (0 : V) (r / 2)) := by
  set c : ℝ := volume.real (ball (0 : V) (r / 2))
  have hc : 0 < c := Metric.measureReal_ball_pos volume _ (by positivity)
  set G : V → ℝ := fun x ↦ rexp (b * r ^ 2 / 4) * rexp (-(b / 2) * ‖x‖ ^ 2)
  have hG : Integrable G := by
    refine Integrable.const_mul ?_ _
    simpa using TauCeti.integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := V) (b := b / 2)
      (by positivity) 0
  -- Every finite partial sum, times `c`, is at most `∫ G`.
  have hsum (s : Finset ι) : ∑ i ∈ s, rexp (-b * ‖v i‖ ^ 2) ≤
      (∫ x, G x) / c := by
    rw [le_div_iff₀ hc, Finset.sum_mul]
    calc ∑ i ∈ s, rexp (-b * ‖v i‖ ^ 2) * c
        = ∑ i ∈ s, ∫ _ in ball (v i) (r / 2), rexp (-b * ‖v i‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.addHaar_real_ball_center]
      _ ≤ ∑ i ∈ s, ∫ x in ball (v i) (r / 2), G x := by
          refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_on (integrableOn_const
            measure_ball_lt_top.ne) hG.integrableOn measurableSet_ball fun x hx ↦ ?_
          exact exp_neg_mul_norm_sq_le hb hx
      _ = ∫ x in ⋃ i ∈ s, ball (v i) (r / 2), G x :=
          (integral_biUnion_finset s (fun _ _ ↦ measurableSet_ball)
            (fun i _ j _ hij ↦ ball_disjoint_ball (by linarith [hv hij]))
            fun _ _ ↦ hG.integrableOn).symm
      _ ≤ ∫ x, G x := setIntegral_le_integral hG (.of_forall fun x ↦ by positivity)
  have hint : ∫ x, G x = rexp (b * r ^ 2 / 4) * (π / (b / 2)) ^ (Module.finrank ℝ V / 2 : ℝ) := by
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  have hS : Summable (fun i ↦ rexp (-b * ‖v i‖ ^ 2)) :=
    summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hsum
  refine ⟨hS, ?_⟩
  rw [← hint]
  exact hS.tsum_le_of_sum_le hsum

end TauCeti
