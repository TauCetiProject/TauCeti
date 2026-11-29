/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Radial.Weight

/-!
# Lower bound for the integral against a quadratic radial weight
-/

public section

open MeasureTheory Metric Set
open scoped Topology

namespace TauCeti

/-- A quadratic radial weight bounds the mass of the smaller concentric ball. -/
theorem sq_mul_integral_ball_le_integral_radialWeight {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) {p : X} {r t : ℝ}
    (ht : 0 ≤ t) (hc : IsCompact (closedBall p r)) :
    (2 * t ^ 2) * ∫ y in ball p (r - 2 * t), f y ∂μ ≤
      ∫ y in ball p r, f y * (r - dist p y) ^ 2 / 2 ∂μ := by
  have hsub : ball p (r - 2 * t) ⊆ ball p r := ball_subset_ball (by linarith)
  have hsmall : ball p (r - 2 * t) ⊆ closedBall p r := hsub.trans ball_subset_closedBall
  have hw : Continuous (fun y ↦ f y * (r - dist p y) ^ 2 / 2) := by fun_prop
  have hi := hw.continuousOn.integrableOn_compact' (μ := μ) hc isClosed_closedBall.measurableSet
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ y in ball p (r - 2 * t), f y * (r - dist p y) ^ 2 / 2 ∂μ := by
      refine setIntegral_mono_on
        (((continuous_const.mul hf).continuousOn.integrableOn_compact' hc
          isClosed_closedBall.measurableSet).mono_set hsmall)
        (hi.mono_set hsmall) isOpen_ball.measurableSet fun y hy ↦ ?_
      have hd : 2 * t ≤ r - dist p y := by
        rw [mem_ball, dist_comm] at hy
        linarith
      have hsq := sq_le_sq' (by linarith : -(r - dist p y) ≤ 2 * t) hd
      have hweight : 2 * t ^ 2 ≤ (r - dist p y) ^ 2 / 2 := by linarith
      calc
        _ ≤ (r - dist p y) ^ 2 / 2 * f y := mul_le_mul_of_nonneg_right hweight (hf₀ y)
        _ = _ := by ring
    _ ≤ _ := setIntegral_mono_set (hi.mono_set ball_subset_closedBall)
      (ae_of_all _ fun y ↦ div_nonneg (mul_nonneg (hf₀ y) (sq_nonneg _)) (by norm_num))
      (Filter.Eventually.of_forall hsub)

end TauCeti
