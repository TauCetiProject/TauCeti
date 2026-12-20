/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.BallAverage
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Pointwise decay of broad convolution kernels

Convolution with the mass-preserving broad dilations of an essentially bounded, compactly
supported kernel tends to zero at every point on Bochner `Lᵖ`, for `1 ≤ p < ∞`. The bound by
an average of the norm over a growing ball includes the endpoint `p = 1`, where convergence
in `L¹` need not hold. No cancellation of the kernel is required.
-/

public noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module
open scoped Convolution ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace 𝕜 V] [CompleteSpace V]

/-- Convolution with broad mass-preserving dilations of a bounded compactly supported kernel
vanishes at each point for every Bochner `Lᵖ` input with `1 ≤ p < ∞`. -/
theorem tendsto_convolution_dilation_atTop (k : E → 𝕜)
    (hk : AEStronglyMeasurable k μ) (hkc : HasCompactSupport k) {K : ℝ}
    (hK : ∀ᵐ y ∂μ, ‖k y‖ ≤ K) {f : E → V} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (x : E) :
    Tendsto (fun r : ℝ ↦
      ((fun y ↦ (r ^ finrank ℝ E)⁻¹ • k (r⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hkc.isCompact.isBounded.subset_ball (0 : E)
  let R := max R₀ 1
  have hR : 0 < R := one_pos.trans_le (le_max_right _ _)
  have hs : Function.support k ⊆ ball 0 R :=
    (subset_tsupport k).trans (hR₀.trans (ball_subset_ball (le_max_left _ _)))
  have hg : MemLp (fun y ↦ f (x - y)) p μ :=
    hf.comp_measurePreserving (μ.measurePreserving_sub_left x)
  have hlim := (tendsto_ballAverage_atTop hg.norm hp hp_top 0).comp
    (tendsto_id.atTop_mul_const hR)
  have hbound := hlim.const_mul (K * μ.real (ball (0 : E) R))
  simp only [mul_zero] at hbound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hi : IntegrableOn (fun y ↦ f (x - y)) (ball 0 (r * R)) μ := by
    have : IsFiniteMeasure (μ.restrict (ball (0 : E) (r * R))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (hg.restrict _).integrable hp
  simpa only [convolution_def, lsmul_apply, smul_zero, sub_zero, ballAverage_apply,
    Function.comp_apply, id_eq]
    using norm_integral_comp_inv_smul_smul_sub_le k hk hs hK hr hi (0 : V)

end TauCeti
