/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Truncation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.BroadDilation
import TauCeti.Analysis.Convolution.LebesguePoint
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Pointwise Petermichl cutoff errors

The integrable error in replacing a continuous Petermichl scale average by a sharp spatial
Hilbert cutoff vanishes after convolution at both ends of the scale range. At the small end,
its zero integral gives convergence at every Lebesgue point of the input. At the large end,
boundedness and compact support give convergence at every spatial point for `Lᵖ` inputs,
`1 ≤ p < ∞`. Consequently the continuous scale averages and `-1/8` times the spatial
truncations with kernel `1/t` have the same pointwise limit, whenever either limit exists,
with the two cutoffs varying independently.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (truncation errors in Petermichl's representation).
-/

public noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric
open scoped Convolution ENNReal Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {f : ℝ → X} {p : ℝ≥0∞}

/-- The small-scale cutoff error vanishes at every prescribed Lebesgue value of the input. -/
theorem tendsto_convolution_petermichlTruncationError_nhdsGT_zero {x : ℝ}
    (hf : IntegrableAtFilter f (𝓝 x) volume) {v : X}
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦
      ((fun y ↦ r⁻¹ * petermichlTruncationError (r⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x)
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [Module.finrank_self, pow_one, smul_eq_mul, integral_petermichlTruncationError,
    zero_smul] using convolution_tendsto_right_of_tendsto_average_norm_sub
      petermichlTruncationError measurable_petermichlTruncationError.aestronglyMeasurable
      hasCompactSupport_petermichlTruncationError (.of_forall norm_petermichlTruncationError_le)
      hf hv

/-- The large-scale cutoff error vanishes at every point for finite-exponent `Lᵖ` inputs. -/
theorem tendsto_convolution_petermichlTruncationError_atTop (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p volume) (x : ℝ) :
    Tendsto (fun r : ℝ ↦
      ((fun y ↦ r⁻¹ * petermichlTruncationError (r⁻¹ * y)) ⋆[lsmul ℝ ℝ] f) x)
      atTop (𝓝 0) := by
  simpa only [Module.finrank_self, pow_one, smul_eq_mul] using
    tendsto_convolution_dilation_atTop petermichlTruncationError
      measurable_petermichlTruncationError.aestronglyMeasurable
      hasCompactSupport_petermichlTruncationError (.of_forall norm_petermichlTruncationError_le)
      hf hp hp_top x

omit [CompleteSpace X] in
private theorem integrable_dilate_error_smul (hp : 1 ≤ p) (hf : MemLp f p volume)
    {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    Integrable (fun y ↦ (r⁻¹ * petermichlTruncationError (r⁻¹ * y)) • f (x - y)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hs : HasCompactSupport (fun y ↦ r⁻¹ * petermichlTruncationError (r⁻¹ * y)) := by
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def] using
      (hasCompactSupport_petermichlTruncationError.comp_smul (inv_ne_zero hr)).smul_left
        (f := fun _ : ℝ ↦ r⁻¹)
  have hm : AEStronglyMeasurable (fun y ↦ r⁻¹ * petermichlTruncationError (r⁻¹ * y)) volume :=
    (measurable_const.mul (measurable_petermichlTruncationError.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hb : ∀ᵐ y : ℝ, ‖r⁻¹ * petermichlTruncationError (r⁻¹ * y)‖ ≤ ‖r⁻¹‖ * (3 / 4) := by
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_petermichlTruncationError_le _) (norm_nonneg _)
  exact ConvolutionExists.of_memLp_memLp (L := lsmul ℝ ℝ)
    (hs.memLp_of_bound (p := p.conjExponent) hm _ hb) hf x

/-- At every Lebesgue point, the difference between the continuous scale average and the
corresponding annular Hilbert kernel tends to zero after convolution. The cutoffs tend
independently to zero and infinity. -/
theorem tendsto_convolution_integral_dilate_petermichlCorrelation_add
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : MemLp f p volume) {x : ℝ} {v : X}
    (hv : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - v‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ab : ℝ × ℝ ↦
      ((fun y ↦ (∫ t in ab.1..ab.2, petermichlCorrelation (y / t) / t ^ 2) +
        if ab.1 ≤ |y| ∧ |y| < ab.2 then 1 / (8 * y) else 0) ⋆[lsmul ℝ ℝ] f) x)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 0) := by
  have hs := tendsto_convolution_petermichlTruncationError_nhdsGT_zero
    (hf.locallyIntegrable hp x) hv
  have hl := tendsto_convolution_petermichlTruncationError_atTop hp hp_top hf x
  have hlim := (hs.comp tendsto_fst).sub (hl.comp tendsto_snd)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 :=
    hpos.and
      ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono inf_le_left)
  filter_upwards [hsmall.prod_mk (eventually_ge_atTop (1 : ℝ))] with ab hab
  have ha := hab.1.1
  have hb : 0 < ab.2 := one_pos.trans_le hab.2
  have hab' : ab.1 ≤ ab.2 := hab.1.2.le.trans hab.2
  simp only [Function.comp_apply, convolution_def, lsmul_apply]
  rw [← integral_sub (integrable_dilate_error_smul hp hf ha.ne' x)
      (integrable_dilate_error_smul hp hf hb.ne' x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_dilate_petermichlCorrelation_eq_petermichlTruncationError_sub ha hab']
  simp only [sub_add_cancel, sub_smul, div_eq_mul_inv, mul_comm y]

/-- For every finite-exponent Bochner `Lᵖ` input, the convolved continuous and spatial cutoff
errors vanish almost everywhere as the two cutoffs tend independently to their endpoints. -/
theorem ae_tendsto_convolution_integral_dilate_petermichlCorrelation_add
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : MemLp f p volume) :
    ∀ᵐ x, Tendsto (fun ab : ℝ × ℝ ↦
      ((fun y ↦ (∫ t in ab.1..ab.2, petermichlCorrelation (y / t) / t ^ 2) +
        if ab.1 ≤ |y| ∧ |y| < ab.2 then 1 / (8 * y) else 0) ⋆[lsmul ℝ ℝ] f) x)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_ball_norm_sub volume
    (hf.locallyIntegrable hp)] with x hx
  exact tendsto_convolution_integral_dilate_petermichlCorrelation_add hp hp_top hf hx

end TauCeti
