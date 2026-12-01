/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Wasserstein distance under upper clipping on the real line

Clipping a law at a level moves every point to its nearest point in the lower half-line.
Its extended Wasserstein distance to the clipped law is exactly the extended Lᵖ seminorm of
its excess above the level. If a law has positive mass above every level, its W∞ distance
to every law carried by a lower half-line is infinite.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

/-- Clipping the real line at `c` attains the nearest-point lower bound for every measure
and every Wasserstein exponent. -/
@[simp] theorem wassersteinEDist_map_min (μ : Measure ℝ) (p : ℝ≥0∞) (c : ℝ) :
    wassersteinEDist p μ (μ.map fun x ↦ min x c) =
      eLpNorm (fun x ↦ ENNReal.ofReal (x - c)) p μ := by
  have hm : Measurable (fun x : ℝ ↦ min x c) := by fun_prop
  refine le_antisymm ((wassersteinEDist_map_le measurable_edist hm.aemeasurable p).trans_eq ?_)
    ?_
  · apply eLpNorm_congr_ae
    filter_upwards with x
    by_cases h : x ≤ c
    · simp [min_eq_left h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h)]
    · simp [min_eq_right (le_of_not_ge h), edist_dist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
  · have hs : ∀ᵐ y ∂(μ.map fun x ↦ min x c), y ∈ Iic c :=
      (ae_map_iff hm.aemeasurable measurableSet_Iic).2 (.of_forall fun x ↦ min_le_right x c)
    simpa only [Real.infEDist_Iic] using eLpNorm_infEDist_le_wassersteinEDist (μ := μ) hs p

/-- A source with positive mass above every level is at infinite W∞ distance from any
target carried by a lower half-line. -/
theorem wassersteinEDist_top_eq_top_of_forall_Ioi_ne_zero {μ ν : Measure ℝ}
    (hμ : ∀ r : ℝ, μ (Ioi r) ≠ 0) {c : ℝ} (hν : ∀ᵐ y ∂ν, y ≤ c) :
    wassersteinEDist ∞ μ ν = ∞ := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x - c)
  have hlower : eLpNorm f ∞ μ ≤ wassersteinEDist ∞ μ ν := by
    simpa only [f, Real.infEDist_Iic] using
      eLpNorm_infEDist_le_wassersteinEDist (μ := μ) (s := Iic c) hν ∞
  by_contra h
  have hfin : eLpNorm f ∞ μ ≠ ∞ := ne_top_of_le_ne_top h hlower
  have hf : AEStronglyMeasurable f μ :=
    (ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, f x ≤ eLpNorm f ∞ μ := by
    rw [eLpNorm_exponent_top hf]
    simpa only [eNorm_eq_self] using eNorm_ae_le_eLpNormEssSup f μ
  have hcut : ∀ᵐ x ∂μ, x ≤ c + (eLpNorm f ∞ μ).toReal := by
    filter_upwards [hbound] with x hx
    have hx' := ENNReal.toReal_mono hfin hx
    dsimp [f] at hx'
    rw [ENNReal.toReal_ofReal'] at hx'
    linarith [le_max_left (x - c) 0]
  apply hμ (c + (eLpNorm f ∞ μ).toReal)
  simpa only [not_le, Ioi] using ae_iff.mp hcut

end TauCeti
