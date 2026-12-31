/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InfiniteDimensional

/-!
# Divergence of integrals against a nonintegrable norm power

On a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar measure,
the power `‖x - b‖ ^ a` is not integrable near `b` when `a ≤ -d`. So its integral against a power of
the norm of any function that is continuous and nonzero at `b` is infinite. In infinite dimension
the same holds for every `a ≤ 0`, since all balls have infinite measure; this is the same condition
`a ≤ -d` for `d = Module.finrank ℝ E = 0`.

## Main results

* `MeasureTheory.Measure.lintegral_enorm_rpow_mul_ofReal_norm_sub_rpow_eq_top`:
  `∫ ‖u‖ ^ p ‖x - b‖ ^ a = ∞` for `a ≤ -d` when `u` is continuous at `b` and `u b ≠ 0`.
-/

public section

open MeasureTheory Metric Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- For `a ≤ -d`, the integral of `‖x - b‖ ^ a` over every neighbourhood of `b` is infinite. -/
private theorem setLIntegral_ofReal_norm_sub_rpow_eq_top {a : ℝ}
    (ha : a ≤ -(Module.finrank ℝ E : ℝ)) {b : E} {S : Set E} (hS : S ∈ 𝓝 b) :
    ∫⁻ x in S, ENNReal.ofReal (‖x - b‖ ^ a) ∂μ = ∞ := by
  by_cases hE : FiniteDimensional ℝ E
  · rw [← TauCeti.setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (mu := μ) ha
      (mem_interior_iff_mem_nhds.2 hS)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [μ.ae_ne b] with x hx
    rw [← ofReal_norm, norm_sub_rev,
      ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx.symm))]
  · -- On a small punctured ball, which has infinite measure, the integrand is at least `1`.
    rw [Module.finrank_of_not_finite hE, Nat.cast_zero, neg_zero] at ha
    obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 hS
    have hball : μ (ball b (min r 1) \ {b}) = ∞ := top_unique <| by
      refine le_trans (le_of_eq ?_) le_measure_sdiff
      rw [μ.addHaar_ball_eq_top_of_not_finiteDimensional hE b (lt_min hr one_pos),
        ENNReal.top_sub isCompact_singleton.measure_ne_top]
    refine top_unique ?_
    calc ∞ = ∫⁻ _ in ball b (min r 1) \ {b}, 1 ∂μ := by rw [setLIntegral_one, hball]
      _ ≤ ∫⁻ x in ball b (min r 1) \ {b}, ENNReal.ofReal (‖x - b‖ ^ a) ∂μ := by
          refine setLIntegral_mono' (measurableSet_ball.diff (measurableSet_singleton b))
            fun x hx ↦ ENNReal.one_le_ofReal.2 ?_
          have hx1 : ‖x - b‖ < min r 1 := mem_ball_iff_norm.1 hx.1
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.2 (sub_ne_zero.2 hx.2))
            (hx1.le.trans (min_le_right _ _)) ha
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (‖x - b‖ ^ a) ∂μ :=
          lintegral_mono_set (sdiff_subset.trans ((ball_subset_ball (min_le_left _ _)).trans hrS))

/-- **Divergence against a nonintegrable norm power.** Let `d` be `Module.finrank ℝ E`, which is `0`
in infinite dimension. On a nontrivial space, if `u` is continuous at `b` with `u b ≠ 0` and
`a ≤ -d`, then `∫ ‖u‖ ^ p ‖x - b‖ ^ a = ∞`. -/
theorem MeasureTheory.Measure.lintegral_enorm_rpow_mul_ofReal_norm_sub_rpow_eq_top
    {F : Type*} [NormedAddGroup F] (p : ℝ) {a : ℝ} (ha : a ≤ -(Module.finrank ℝ E : ℝ)) {u : E → F}
    {b : E} (hu : ContinuousAt u b) (hb : u b ≠ 0) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x - b‖ ^ a) ∂μ = ∞ := by
  simp_rw [mul_comm (‖u _‖ₑ ^ p)]
  exact LowerSemicontinuousAt.lintegral_mul_eq_top (b := b)
    (ENNReal.continuous_rpow_const.continuousAt.comp hu.eNorm).lowerSemicontinuousAt
    (ENNReal.rpow_pos (eNorm_pos.2 hb) eNorm_ne_top).ne' fun _ hS ↦
      setLIntegral_ofReal_norm_sub_rpow_eq_top μ ha hS
