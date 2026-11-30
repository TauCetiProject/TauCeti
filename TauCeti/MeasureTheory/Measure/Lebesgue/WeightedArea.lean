/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Weighted area measures on the complex plane

For a set `U ⊆ ℂ` and a real weight `w`, the weighted area measure `w(z) dA(z)` on `U` is
`TauCeti.weightedAreaMeasure U w`, Lebesgue measure on `U` with density `w` (negative values of `w`
count as `0`). It is concentrated on `U` when `U` is measurable
(`TauCeti.ae_mem_weightedAreaMeasure`). When `w` is continuous and positive on `U`, Lebesgue
measure on each compact subset of `U` is at most a finite multiple of it
(`TauCeti.exists_restrict_le_smul_weightedAreaMeasure`).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The weighted area measure `w(z) dA(z)` on a set `U ⊆ ℂ`, for a real weight `w`; negative
values of `w` count as `0`. -/
@[expose] def weightedAreaMeasure (U : Set ℂ) (w : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict U).withDensity fun z ↦ ENNReal.ofReal (w z)

variable {U : Set ℂ} {w : ℂ → ℝ}

/-- The weighted area measure of a measurable set `A` is the integral of the weight over
`A ∩ U`. -/
theorem weightedAreaMeasure_apply {A : Set ℂ} (hA : MeasurableSet A) :
    weightedAreaMeasure U w A = ∫⁻ z in A ∩ U, ENNReal.ofReal (w z) := by
  rw [weightedAreaMeasure, withDensity_apply _ hA, Measure.restrict_restrict hA]

/-- A weighted area measure on a measurable set `U` is concentrated on `U`. -/
theorem ae_mem_weightedAreaMeasure (hU : MeasurableSet U) : ∀ᵐ x ∂weightedAreaMeasure U w, x ∈ U :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hU)

/-- **Lebesgue measure is dominated by a positive weight.** If `w` is continuous and positive on
`U`, Lebesgue measure on each compact subset `K` of `U` is at most a finite multiple of the
weighted area measure; the factor comes from a positive lower bound for `w` on `K`. -/
theorem exists_restrict_le_smul_weightedAreaMeasure (hw : ContinuousOn w U)
    (hpos : ∀ z ∈ U, 0 < w z) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c ≠ ∞, volume.restrict K ≤ c • weightedAreaMeasure U w := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hw.mono hKU).inv₀ fun z hz ↦ (hpos z (hKU hz)).ne')
  set m : ℝ := max M 0 + 1
  have hm : 0 < m := by positivity
  have hwK : ∀ z ∈ K, m⁻¹ ≤ w z := fun z hz ↦ by
    have h1 := (hM z hz).trans (le_max_left M 0)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos z (hKU hz)))] at h1
    exact (inv_le_comm₀ (hpos z (hKU hz)) hm).1 (h1.trans (lt_add_one _).le)
  refine ⟨ENNReal.ofReal m, ENNReal.ofReal_ne_top, Measure.le_iff.2 fun A hA ↦ ?_⟩
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, weightedAreaMeasure_apply hA]
  have hKm : MeasurableSet (A ∩ K) := hA.inter hK.measurableSet
  calc volume (A ∩ K) = ENNReal.ofReal m * ∫⁻ _ in A ∩ K, ENNReal.ofReal m⁻¹ := by
        rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul hm.le, mul_inv_cancel₀ hm.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal m * ∫⁻ z in A ∩ U, ENNReal.ofReal (w z) := by
      refine mul_le_mul_right ?_ _
      exact (setLIntegral_mono' hKm fun z hz ↦ ENNReal.ofReal_le_ofReal (hwK z hz.2)).trans
        (lintegral_mono_set (inter_subset_inter_right _ hKU))

end TauCeti
