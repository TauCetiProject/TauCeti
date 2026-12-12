/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Hausdorff.Gauge.Basic

/-!
# Finite limits of Hausdorff gauge ratios

A positive finite limiting ratio yields an exact scalar multiple of the reference measure. A
zero limit yields vanishing on reference-finite sets, and global vanishing by σ-finite exhaustion.
The power specializations use Mathlib's native Hausdorff measure.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {f g : ℝ≥0 → ℝ≥0} {L : ℝ≥0}

/-- A finite limiting ratio gives an upper comparison on sets of finite reference mass, or
without a finiteness hypothesis if the limiting ratio is positive. -/
theorem mkMetric_le_of_tendsto_gaugeRatio (hf : f 0 = 0) (hg : ∀ r > 0, 0 < g r)
    (ht : Tendsto (fun r ↦ f r / g r) (𝓝[>] 0) (𝓝 L)) (s : Set X)
    (hs : L ≠ 0 ∨ Measure.mkMetric (extendedGauge g) s ≠ ∞) :
    Measure.mkMetric (extendedGauge f) s ≤ (L : ℝ≥0∞) * Measure.mkMetric (extendedGauge g) s := by
  have hh : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ≥0∞)) (𝓝[>] L) (𝓝 (L : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.tendsto L).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ENNReal.Tendsto.mul_const hh (hs.imp_left ENNReal.coe_ne_zero.mpr))
  filter_upwards [self_mem_nhdsWithin] with c hc
  change L < c at hc
  have hc0 := lt_of_le_of_lt (zero_le : 0 ≤ L) hc
  have hu : ∀ᶠ r in 𝓝 0, f r ≤ c * g r := by
    have H := eventually_nhdsWithin_iff.mp (ht.eventually (gt_mem_nhds hc))
    filter_upwards [H] with r hr
    rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with he | hp
    · simp [← he, hf]
    · exact (div_le_iff₀ (hg r hp)).mp (hr hp).le
  exact mkMetric_extendedGauge_le_smul (X := X) hc0.ne' hu s

/-- At a positive finite limiting ratio the native measures are exactly proportional. -/
theorem mkMetric_eq_smul_of_tendsto_gaugeRatio (hf : IsDimensionGauge f) (hg : IsDimensionGauge g)
    (hL : 0 < L) (ht : Tendsto (fun r ↦ f r / g r) (𝓝[>] 0) (𝓝 L)) :
    (Measure.mkMetric (extendedGauge f) : Measure X) =
      (L : ℝ≥0∞) • Measure.mkMetric (extendedGauge g) := by
  apply le_antisymm
  · intro s
    exact mkMetric_le_of_tendsto_gaugeRatio hf.zero hg.positive ht s (Or.inl hL.ne')
  · intro s
    have hi : Tendsto (fun r ↦ g r / f r) (𝓝[>] 0) (𝓝 L⁻¹) := by
      simpa only [inv_div] using ht.inv₀ hL.ne'
    have h := mkMetric_le_of_tendsto_gaugeRatio hg.zero hf.positive hi s
      (Or.inl (inv_ne_zero hL.ne'))
    change (L : ℝ≥0∞) * Measure.mkMetric (extendedGauge g) s ≤ _
    convert mul_le_mul_right h (L : ℝ≥0∞) using 1
    rw [← mul_assoc, ENNReal.coe_inv hL.ne', ENNReal.mul_inv_cancel
      (ENNReal.coe_ne_zero.mpr hL.ne') ENNReal.coe_ne_top, one_mul]

/-- A zero limiting ratio forces zero mass on every set of finite reference mass. -/
theorem mkMetric_zero_of_tendsto_gaugeRatio_zero (hf : f 0 = 0) (hg : ∀ r > 0, 0 < g r)
    (ht : Tendsto (fun r ↦ f r / g r) (𝓝[>] 0) (𝓝 0)) {s : Set X}
    (hs : Measure.mkMetric (extendedGauge g) s ≠ ∞) :
    Measure.mkMetric (extendedGauge f) s = 0 := by
  exact le_antisymm (by simpa using mkMetric_le_of_tendsto_gaugeRatio hf hg ht s (Or.inr hs))
    (zero_le)

/-- Every nonzero natural power is a dimension gauge. -/
theorem isDimensionGauge_pow {k : ℕ} (hk : k ≠ 0) : IsDimensionGauge (fun r : ℝ≥0 ↦ r ^ k) :=
  ⟨zero_pow hk, fun _ hr ↦ pow_pos hr _, fun _ _ hab ↦ pow_le_pow_left' hab _, by fun_prop⟩

/-- The native power-gauge measure is Hausdorff measure, including in dimension zero. -/
theorem mkMetric_extendedGauge_pow (k : ℕ) :
    (Measure.mkMetric (extendedGauge (fun r : ℝ≥0 ↦ r ^ k)) : Measure X) =
      Measure.hausdorffMeasure (k : ℝ) := by
  apply mkMetric_eq_of_eq_on_finite
  intro r
  simp [ENNReal.rpow_natCast]

/-- A positive finite limiting power ratio identifies the gauge measure on every set. -/
theorem mkMetric_eq_hausdorffMeasure_of_tendsto_ratio {k : ℕ} (hk : k ≠ 0)
    {f : ℝ≥0 → ℝ≥0} (hf : IsDimensionGauge f) {L : ℝ≥0} (hL : 0 < L)
    (ht : Tendsto (fun r ↦ f r / r ^ k) (𝓝[>] 0) (𝓝 L)) :
    (Measure.mkMetric (extendedGauge f) : Measure X) =
      (L : ℝ≥0∞) • Measure.hausdorffMeasure (k : ℝ) := by
  rw [← mkMetric_extendedGauge_pow]
  exact mkMetric_eq_smul_of_tendsto_gaugeRatio hf (isDimensionGauge_pow hk) hL ht

/-- A zero limiting ratio gives global vanishing for a σ-finite reference measure. -/
theorem mkMetric_eq_zero_of_tendsto_ratio_zero {k : ℕ}
    {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0)
    (ht : Tendsto (fun r ↦ f r / r ^ k) (𝓝[>] 0) (𝓝 0))
    [SigmaFinite (Measure.hausdorffMeasure (k : ℝ) : Measure X)] :
    (Measure.mkMetric (extendedGauge f) : Measure X) = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [← iUnion_spanningSets (Measure.hausdorffMeasure (k : ℝ) : Measure X)]
  apply measure_iUnion_null
  intro i
  apply mkMetric_zero_of_tendsto_gaugeRatio_zero hf (fun r hr ↦ pow_pos hr k) ht
  rw [mkMetric_extendedGauge_pow]
  exact (measure_spanningSets_lt_top _ _).ne

end TauCeti
