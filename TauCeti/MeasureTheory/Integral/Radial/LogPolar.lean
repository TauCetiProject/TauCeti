/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Integration in logarithmic polar coordinates

Let `E` be a nontrivial finite-dimensional real normed space of dimension `n` with an additive
Haar measure `μ`. The measure `‖x‖ ^ (-n) dμ` is invariant under dilations, and its image under
`x ↦ log ‖x‖` is `n μ(B(0, 1))` times Lebesgue measure on `ℝ`. For the lower integral of an
almost everywhere measurable function `G ≥ 0` this reads

`∫ ‖x‖ ^ (-n) G(log ‖x‖) dμ = n μ(B(0, 1)) ∫ G(t) dt`.

The formula turns scale-invariant integrals of radial functions, such as the two sides of Hardy's
inequality with power weights, into integrals over the line on which dilations act as
translations.

## Main results

* `TauCeti.quasiMeasurePreserving_log_norm`: the preimage of a null set of the line under
  `x ↦ log ‖x‖` is a null set.
* `TauCeti.lintegral_norm_rpow_neg_finrank_mul_comp_log_norm`: the formula above.
* `TauCeti.lintegral_rpow_mul_comp_log_norm_rpow_mul`: the same formula for an integrand of the
  form `(‖x‖ ^ b G(log ‖x‖)) ^ p ‖x‖ ^ w` with `b p + w = -n`.
* `TauCeti.finrank_mul_measure_ball_mul_lt_mul_iff`: the constant `n μ(B(0, 1))` in these formulas
  cancels from strict inequalities.
-/

public section

open MeasureTheory Set Metric Module
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [BorelSpace E] in
/-- The constant `n μ(B(0, 1))` of integration in polar coordinates is neither `0` nor `∞`, so it
cancels from strict inequalities. -/
theorem finrank_mul_measure_ball_mul_lt_mul_iff (μ : Measure E) [μ.IsAddHaarMeasure]
    {A B : ℝ≥0∞} :
    finrank ℝ E * μ (ball 0 1) * A < finrank ℝ E * μ (ball 0 1) * B ↔ A < B :=
  ENNReal.mul_lt_mul_iff_right
    (mul_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne') (measure_ball_pos μ 0 one_pos).ne')
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)

/-- `TauCeti.lintegral_norm_rpow_neg_finrank_mul_comp_log_norm` for a measurable function. -/
private theorem lintegral_norm_rpow_neg_finrank_mul_comp_log_norm_of_measurable
    (μ : Measure E) [μ.IsAddHaarMeasure] {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-(finrank ℝ E : ℝ))) * G (Real.log ‖x‖) ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, G t := by
  have hexp : ((finrank ℝ E - 1 : ℕ) : ℝ) + -(finrank ℝ E : ℝ) = -1 := by
    rw [Nat.cast_sub finrank_pos, Nat.cast_one]
    ring
  rw [lintegral_fun_norm_addHaar (f := fun r ↦ ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) *
    G (Real.log r)) ((measurable_id.pow_const _).ennreal_ofReal.mul (hG.comp Real.measurable_log))]
  congr 1
  calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) *
        (ENNReal.ofReal (r ^ (-(finrank ℝ E : ℝ))) * G (Real.log r))
      = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r⁻¹ * G (Real.log r) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        rw [← mul_assoc, ← Real.rpow_natCast, ← ENNReal.ofReal_rpow_add hr, hexp,
          Real.rpow_neg_one]
    _ = ∫⁻ r, G (Real.log r) ∂multHaar := (lintegral_multHaar_eq_setLIntegral _).symm
    _ = ∫⁻ t, G t := by simp [lintegral_multHaar_eq_lintegral_exp]

/-- On a nontrivial space the preimage under `x ↦ log ‖x‖` of a Lebesgue null set of the line is a
null set. -/
theorem quasiMeasurePreserving_log_norm (μ : Measure E) [μ.IsAddHaarMeasure] :
    QuasiMeasurePreserving (fun x : E ↦ Real.log ‖x‖) μ volume := by
  have hm : Measurable fun x : E ↦ Real.log ‖x‖ := Real.measurable_log.comp measurable_norm
  refine ⟨hm.aemeasurable, .mk fun s hs hs0 ↦ ?_⟩
  have h := lintegral_norm_rpow_neg_finrank_mul_comp_log_norm_of_measurable μ
    (measurable_one.indicator hs : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)))
  rw [lintegral_indicator_one hs, hs0, mul_zero] at h
  replace h := (lintegral_eq_zero_iff ((measurable_norm.pow_const _).ennreal_ofReal.mul
    ((measurable_one.indicator hs).comp hm))).1 h
  rw [Measure.map_apply hm hs, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h, μ.ae_ne 0] with x hx hx0 hxs
  refine (pow_pos (norm_pos_iff.2 hx0) (finrank ℝ E)).not_ge ?_
  simpa [indicator_of_mem (mem_preimage.1 hxs)] using hx

/-- **Integration in logarithmic polar coordinates.** On a nontrivial space of dimension `n`, for
almost everywhere measurable `G : ℝ → ℝ≥0∞`,
`∫⁻ x, ‖x‖ ^ (-n) * G (log ‖x‖) ∂μ = n * μ (ball 0 1) * ∫⁻ t, G t`. -/
theorem lintegral_norm_rpow_neg_finrank_mul_comp_log_norm (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : ℝ → ℝ≥0∞} (hG : AEMeasurable G) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-(finrank ℝ E : ℝ))) * G (Real.log ‖x‖) ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, G t := by
  rw [lintegral_congr_ae hG.ae_eq_mk,
    ← lintegral_norm_rpow_neg_finrank_mul_comp_log_norm_of_measurable μ hG.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [(quasiMeasurePreserving_log_norm μ).ae hG.ae_eq_mk] with x hx
  rw [hx]

/-- **Integration in logarithmic polar coordinates**, for the `p`-th power of a radial function
`‖x‖ ^ b * G (log ‖x‖)` against a power weight `‖x‖ ^ w`: if `b * p + w = -n`, where `n` is the
dimension, the powers of `‖x‖` combine to the scale-invariant weight `‖x‖ ^ (-n)`. -/
theorem lintegral_rpow_mul_comp_log_norm_rpow_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {G : ℝ → ℝ≥0∞} (hG : AEMeasurable G) {p b w : ℝ}
    (hw : b * p + w = -(finrank ℝ E : ℝ)) :
    ∫⁻ x, (ENNReal.ofReal (‖x‖ ^ b) * G (Real.log ‖x‖)) ^ p * ENNReal.ofReal (‖x‖ ^ w) ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, G t ^ p := by
  rw [← lintegral_norm_rpow_neg_finrank_mul_comp_log_norm μ (hG.pow_const p)]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.ae_ne 0] with x hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hb : 0 < ‖x‖ ^ b := Real.rpow_pos_of_pos hx' b
  -- the power distributes over the product, since the factor `‖x‖ ^ b` is neither `0` nor `∞`
  have hmul : (ENNReal.ofReal (‖x‖ ^ b) * G (Real.log ‖x‖)) ^ p =
      G (Real.log ‖x‖) ^ p * ENNReal.ofReal (‖x‖ ^ (b * p)) := by
    rw [mul_comm (ENNReal.ofReal _), ENNReal.mul_rpow_of_ne_zero_of_ne_top _
      (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos hb,
      ← Real.rpow_mul hx'.le]
  calc (ENNReal.ofReal (‖x‖ ^ b) * G (Real.log ‖x‖)) ^ p * ENNReal.ofReal (‖x‖ ^ w)
      = G (Real.log ‖x‖) ^ p *
          (ENNReal.ofReal (‖x‖ ^ (b * p)) * ENNReal.ofReal (‖x‖ ^ w)) := by rw [hmul, mul_assoc]
    _ = G (Real.log ‖x‖) ^ p * ENNReal.ofReal (‖x‖ ^ (-(finrank ℝ E : ℝ))) := by
        rw [← ENNReal.ofReal_rpow_add hx', hw]
    _ = ENNReal.ofReal (‖x‖ ^ (-(finrank ℝ E : ℝ))) * G (Real.log ‖x‖) ^ p := mul_comm _ _

end TauCeti
