/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Hausdorff.Gauge.Ratio
public import TauCeti.MeasureTheory.Measure.Hausdorff.Gauge.Cover

/-!
# Radius and diameter comparisons for dimension gauges

The closed-ball value is at most the native diameter value. Local doubling gives the reverse
inequality up to the doubling factor. A limiting power ratio in (0,∞) gives the factor 2 ^ k even
without monotonicity of the ratio. At zero limit, both values vanish on sets of finite reference
measure. The comparisons are inequalities between different covering conventions.

## References

* V. Beresnevich and S. Velani, *A Mass Transference Principle and the Duffin–Schaeffer
  conjecture for Hausdorff measures*, §2.1 and Remark 3.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {f : ℝ≥0 → ℝ≥0}

private theorem half_extendedGauge_eq (s : Set X) :
    Measure.mkMetric (extendedGauge (fun r ↦ f (r / 2))) s =
      Measure.mkMetric (fun d ↦ extendedGauge f (d / 2)) s := by
  apply congrArg (fun μ : Measure X ↦ μ s)
  apply mkMetric_eq_of_eq_on_finite
  intro r
  rw [extendedGauge_coe, ← ENNReal.coe_ofNat, ← ENNReal.coe_div, extendedGauge_coe]
  norm_num

/-- A local doubling bound compares the closed-ball cost and the diameter gauge on every set. -/
theorem radiusCoverValue_doubling_bounds [Nonempty X] (hf : IsDimensionGauge f) {K : ℝ≥0}
    (hK : K ≠ 0) (h : ∀ᶠ r in 𝓝 0, f (2 * r) ≤ K * f r) (s : Set X) :
    radiusCoverValue (extendedGauge f) s ≤ Measure.mkMetric (extendedGauge f) s ∧
    Measure.mkMetric (extendedGauge f) s ≤ (K : ℝ≥0∞) * radiusCoverValue (extendedGauge f) s := by
  refine ⟨radiusCoverValue_le_mkMetric hf.extendedGauge_zero s, ?_⟩
  have ht : Tendsto (fun r : ℝ≥0 ↦ r / 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (2 : ℝ≥0)).tendsto 0
  have hh : ∀ᶠ r in 𝓝 0, f r ≤ K * f (r / 2) := by
    filter_upwards [ht.eventually h] with r hr
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0), mul_comm] using hr
  have hu := mkMetric_extendedGauge_le_smul (X := X) hK hh s
  rw [smul_apply, smul_eq_mul, half_extendedGauge_eq] at hu
  exact hu.trans (mul_le_mul_right
    (mkMetric_half_le_radiusCoverValue (monotone_extendedGauge hf.mono) s) _)

/-- For a ratio tending to infinity the comparison constant is exactly the doubling bound 2 ^ k. -/
theorem radiusCoverValue_ratio_bounds [Nonempty X] {k : ℕ} (hf : IsDimensionGauge f)
    (h : GaugeRatioMonotone k f) (ht : Tendsto (fun r ↦ f r / r ^ k) (𝓝[>] 0) atTop)
    (s : Set X) :
    radiusCoverValue (extendedGauge f) s ≤ Measure.mkMetric (extendedGauge f) s ∧
    Measure.mkMetric (extendedGauge f) s ≤
      (2 : ℝ≥0∞) ^ k * radiusCoverValue (extendedGauge f) s := by
  obtain ⟨R, hR, ha⟩ := h.exists_antitoneOn_of_tendsto_atTop ht
  simpa only [ENNReal.coe_pow, ENNReal.coe_ofNat] using radiusCoverValue_doubling_bounds hf
    (pow_ne_zero k (by norm_num : (2 : ℝ≥0) ≠ 0))
    (eventually_dilateGauge_le hR (by norm_num : (1 : ℝ≥0) ≤ 2) ha hf.zero) s

variable {k : ℕ}

/-- Finite positive limiting ratio gives the same radius comparison, even if the
ratio is monotone in the other direction or has no eventual monotonicity at all. -/
theorem radiusCoverValue_finiteRatio_bounds [Nonempty X] (hf : IsDimensionGauge f) {L : ℝ≥0}
    (hL : 0 < L) (ht : Tendsto (fun r ↦ f r / r ^ k) (𝓝[>] 0) (𝓝 L)) (s : Set X) :
    radiusCoverValue (extendedGauge f) s ≤ Measure.mkMetric (extendedGauge f) s ∧
    Measure.mkMetric (extendedGauge f) s ≤
      (2 : ℝ≥0∞) ^ k * radiusCoverValue (extendedGauge f) s := by
  refine ⟨radiusCoverValue_le_mkMetric hf.extendedGauge_zero s, ?_⟩
  have hh : Tendsto (fun r : ℝ≥0 ↦ r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (2 : ℝ≥0)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 < r / 2
      exact div_pos (show 0 < r from hr) (by norm_num)
  have he : Tendsto (fun r ↦ f r / f (r / 2)) (𝓝[>] 0) (𝓝 (2 ^ k)) := by
    have H := (ht.div (ht.comp hh) hL.ne').mul_const (2 ^ k)
    rw [div_self hL.ne', one_mul] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    change f r / r ^ k / (f (r / 2) / (r / 2) ^ k) * 2 ^ k = f r / f (r / 2)
    rw [div_pow]
    field_simp [hr.ne', (hf.positive _ (div_pos hr (by norm_num : (0 : ℝ≥0) < 2))).ne']
  have hu := mkMetric_le_of_tendsto_gaugeRatio hf.zero
    (g := fun r ↦ f (r / 2)) (fun r hr ↦ hf.positive _ (div_pos hr (by norm_num))) he s
    (Or.inl (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)))
  rw [half_extendedGauge_eq, ENNReal.coe_pow, ENNReal.coe_ofNat] at hu
  exact hu.trans (mul_le_mul_right
    (mkMetric_half_le_radiusCoverValue (monotone_extendedGauge hf.mono) s) _)

/-- Both covering conventions vanish on reference-finite sets when the limiting ratio is zero. -/
theorem radiusCoverValue_eq_zero_of_ratio_zero [Nonempty X] (hf : IsDimensionGauge f)
    (ht : Tendsto (fun r ↦ f r / r ^ k) (𝓝[>] 0) (𝓝 0)) {s : Set X}
    (hs : Measure.hausdorffMeasure (k : ℝ) s ≠ ∞) : radiusCoverValue (extendedGauge f) s = 0 := by
  apply le_antisymm _ zero_le
  refine (radiusCoverValue_le_mkMetric hf.extendedGauge_zero s).trans_eq ?_
  apply mkMetric_zero_of_tendsto_gaugeRatio_zero hf.zero (fun r hr ↦ pow_pos hr k) ht
  rwa [mkMetric_extendedGauge_pow]

end TauCeti
