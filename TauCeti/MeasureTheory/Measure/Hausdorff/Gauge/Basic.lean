/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Dimension gauges and changes of diameter scale

A dimension gauge is a continuous monotone function on nonnegative radii that vanishes only at
zero. Its extension retains every finite value and takes value infinity at infinity. The native
metric measure depends only on agreement near zero.

If the ratio to a power varies monotonically near zero and tends to infinity, it must be antitone
there. Scaling the diameter argument by a fixed factor C ≥ 1 then costs at most C^k in the measure.

## References

* V. Beresnevich and S. Velani, *A Mass Transference Principle and the Duffin–Schaeffer
  conjecture for Hausdorff measures*, §2.1 and Remark 3.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A dimension gauge on nonnegative radii, continuously extended to zero. -/
structure IsDimensionGauge (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  positive : ∀ r, 0 < r → 0 < f r
  mono : Monotone f
  continuous : Continuous f

/-- A dimension gauge tends to zero as its radius tends to zero. -/
theorem IsDimensionGauge.tendsto_zero {f : ℝ≥0 → ℝ≥0} (hf : IsDimensionGauge f) :
    Tendsto f (𝓝 0) (𝓝 0) := by
  simpa only [hf.zero] using hf.continuous.tendsto 0

/-- Extend a gauge without changing any finite radius. -/
noncomputable def extendedGauge (f : ℝ≥0 → ℝ≥0) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ∞ then ∞ else (f r.toNNReal : ℝ≥0∞)

/-- The extension preserves every finite radius. -/
@[simp] theorem extendedGauge_coe (f : ℝ≥0 → ℝ≥0) (r : ℝ≥0) :
    extendedGauge f r = f r := by simp [extendedGauge]

/-- The chosen extension takes value infinity at infinity, even for bounded gauges. -/
@[simp] theorem extendedGauge_top (f : ℝ≥0 → ℝ≥0) : extendedGauge f ∞ = ∞ := by
  simp [extendedGauge]

/-- The extension of a dimension gauge vanishes at zero. -/
@[simp] theorem IsDimensionGauge.extendedGauge_zero {f : ℝ≥0 → ℝ≥0} (hf : IsDimensionGauge f) :
    extendedGauge f 0 = 0 := by
  simp [extendedGauge, hf.zero]

/-- Extending by infinity preserves monotonicity. -/
theorem monotone_extendedGauge {f : ℝ≥0 → ℝ≥0} (h : Monotone f) :
    Monotone (extendedGauge f) := by
  intro r s hrs
  induction s using ENNReal.recTopCoe with
  | top => simp
  | coe b =>
    induction r using ENNReal.recTopCoe with
    | top => simp at hrs
    | coe a =>
      simpa only [extendedGauge_coe, ENNReal.coe_le_coe] using h (ENNReal.coe_le_coe.mp hrs)

/-- The extension is continuous at zero regardless of the choice of its infinite-radius value. -/
theorem IsDimensionGauge.tendsto_extendedGauge_zero {f : ℝ≥0 → ℝ≥0} (hf : IsDimensionGauge f) :
    Tendsto (extendedGauge f) (𝓝 0) (𝓝 0) := by
  rw [← ENNReal.coe_zero, ENNReal.tendsto_nhds_coe_iff]
  simpa only [Function.comp_def, extendedGauge_coe, ENNReal.coe_zero] using
    (ENNReal.continuous_coe.tendsto 0).comp hf.tendsto_zero

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- At sufficiently small radii a finite multiplicative comparison bounds native metric measure. -/
theorem mkMetric_extendedGauge_le_smul {f g : ℝ≥0 → ℝ≥0} {C : ℝ≥0} (hC : C ≠ 0)
    (h : ∀ᶠ r in 𝓝 0, f r ≤ C * g r) :
    (Measure.mkMetric (extendedGauge f) : Measure X) ≤
      (C : ℝ≥0∞) • Measure.mkMetric (extendedGauge g) := by
  apply Measure.mkMetric_mono_smul ENNReal.coe_ne_top (ENNReal.coe_ne_zero.mpr hC)
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  rw [← ENNReal.coe_zero, ENNReal.nhds_coe, Filter.eventually_map]
  filter_upwards [h] with r hr
  simpa only [Pi.smul_apply, smul_eq_mul, extendedGauge_coe, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe] using hr

/-- Agreement at finite radii suffices, even if the choices at infinity differ. -/
theorem mkMetric_eq_of_eq_on_finite {m n : ℝ≥0∞ → ℝ≥0∞}
    (h : ∀ r : ℝ≥0, m r = n r) : (Measure.mkMetric m : Measure X) = Measure.mkMetric n := by
  have he : m =ᶠ[𝓝 0] n := by
    change ∀ᶠ r in 𝓝 (0 : ℝ≥0∞), m r = n r
    rw [← ENNReal.coe_zero, ENNReal.nhds_coe, Filter.eventually_map]
    exact Filter.Eventually.of_forall h
  exact le_antisymm (Measure.mkMetric_mono he.le) (Measure.mkMetric_mono he.symm.le)

/-- The normalized gauge has one order direction on a positive initial interval. -/
@[expose] def GaugeRatioMonotone (k : ℕ) (f : ℝ≥0 → ℝ≥0) : Prop :=
  ∃ R : ℝ≥0, 0 < R ∧ (MonotoneOn (fun r ↦ f r / r ^ k) (Ioc 0 R) ∨
    AntitoneOn (fun r ↦ f r / r ^ k) (Ioc 0 R))

/-- The witness interval may be chosen below any prescribed positive cutoff. -/
theorem GaugeRatioMonotone.exists_cutoff_le {k : ℕ} {f : ℝ≥0 → ℝ≥0}
    (h : GaugeRatioMonotone k f) {S : ℝ≥0} (hS : 0 < S) :
    ∃ R : ℝ≥0, 0 < R ∧ R ≤ S ∧ (MonotoneOn (fun r ↦ f r / r ^ k) (Ioc 0 R) ∨
      AntitoneOn (fun r ↦ f r / r ^ k) (Ioc 0 R)) := by
  obtain ⟨R, hR, hdir⟩ := h
  have hsub : Ioc 0 (min R S) ⊆ Ioc 0 R := Ioc_subset_Ioc le_rfl (min_le_left _ _)
  exact ⟨min R S, lt_min hR hS, min_le_right _ _, hdir.imp (·.mono hsub) (·.mono hsub)⟩

/-- Multiplication by a nonnegative constant preserves the local order direction. -/
theorem GaugeRatioMonotone.const_mul {k : ℕ} {f : ℝ≥0 → ℝ≥0}
    (h : GaugeRatioMonotone k f) (c : ℝ≥0) : GaugeRatioMonotone k (fun r ↦ c * f r) := by
  obtain ⟨R, hR, hdir⟩ := h
  refine ⟨R, hR, ?_⟩
  simp only [mul_div_assoc]
  exact hdir.imp (fun hm a ha b hb hab ↦ mul_le_mul_right (hm ha hb hab) c)
    (fun hm a ha b hb hab ↦ mul_le_mul_right (hm ha hb hab) c)

/-- A locally monotone ratio that diverges at zero must take the antitone direction. -/
theorem GaugeRatioMonotone.exists_antitoneOn_of_tendsto_atTop {k : ℕ} {f : ℝ≥0 → ℝ≥0}
    (h : GaugeRatioMonotone k f) (ht : Tendsto (fun r ↦ f r / r ^ k) (𝓝[>] 0) atTop) :
    ∃ R : ℝ≥0, 0 < R ∧ AntitoneOn (fun r ↦ f r / r ^ k) (Ioc 0 R) := by
  obtain ⟨R, hR, hmono | hanti⟩ := h
  · have hb := ht.eventually_gt_atTop (f R / R ^ k)
    have hsmall : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r < R :=
      (gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, hpos, hrR⟩ := (hb.and (hpos.and hsmall)).exists
    exact (hr.not_ge (hmono ⟨hpos, hrR.le⟩ ⟨hR, le_rfl⟩ hrR.le)).elim
  · exact ⟨R, hR, hanti⟩

/-- A locally antitone power ratio gives the exact dilation bound C^k near zero. -/
theorem eventually_dilateGauge_le {k : ℕ} {f : ℝ≥0 → ℝ≥0} {R C : ℝ≥0}
    (hR : 0 < R) (hC : 1 ≤ C) (h : AntitoneOn (fun r ↦ f r / r ^ k) (Ioc 0 R))
    (hf : f 0 = 0) : ∀ᶠ r in 𝓝 0, f (C * r) ≤ C ^ k * f r := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  filter_upwards [gt_mem_nhds (div_pos hR hc)] with r hr
  rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with he | hp
  · simp [← he, hf]
  have hcr : C * r ≤ R := by simpa [mul_comm] using ((lt_div_iff₀ hc).mp hr).le
  have hrcr : r ≤ C * r := le_mul_of_one_le_left (zero_le : 0 ≤ r) hC
  have hh := h ⟨hp, hrcr.trans hcr⟩ ⟨mul_pos hc hp, hcr⟩ hrcr
  rw [div_le_div_iff₀ (pow_pos (mul_pos hc hp) k) (pow_pos hp k), mul_pow] at hh
  apply (mul_le_mul_iff_left₀ (pow_pos hp k)).mp
  simpa [mul_assoc, mul_left_comm, mul_comm] using hh

/-- Scale comparison for the native diameter gauge. -/
theorem mkMetric_dilateGauge_bounds {k : ℕ} {f : ℝ≥0 → ℝ≥0} (hf : IsDimensionGauge f)
    (h : GaugeRatioMonotone k f) (ht : Tendsto (fun r ↦ f r / r ^ k) (𝓝[>] 0) atTop)
    {C : ℝ≥0} (hC : 1 ≤ C) :
    (Measure.mkMetric (extendedGauge f) : Measure X) ≤
      Measure.mkMetric (extendedGauge (fun r ↦ f (C * r))) ∧
    (Measure.mkMetric (extendedGauge (fun r ↦ f (C * r))) : Measure X) ≤
      ((C ^ k : ℝ≥0) : ℝ≥0∞) • Measure.mkMetric (extendedGauge f) := by
  obtain ⟨R, hR, ha⟩ := h.exists_antitoneOn_of_tendsto_atTop ht
  constructor
  · simpa using mkMetric_extendedGauge_le_smul (X := X) (C := 1) one_ne_zero
      (f := f) (g := fun r ↦ f (C * r)) (Eventually.of_forall fun r ↦ by
        simpa using hf.mono (le_mul_of_one_le_left (zero_le : 0 ≤ r) hC))
  · exact mkMetric_extendedGauge_le_smul (pow_ne_zero _ (lt_of_lt_of_le zero_lt_one hC).ne')
      (eventually_dilateGauge_le hR hC ha hf.zero)

end TauCeti
