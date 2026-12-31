/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Weighted area measures on the complex plane

For a set `U ⊆ ℂ` and a real weight `w`, the weighted area measure `w(z) dA(z)` on `U` is
`TauCeti.weightedAreaMeasure U w`, Lebesgue measure on `U` with density `w` (negative values of `w`
count as `0`). Integrals against it are weighted integrals over `U`
(`TauCeti.lintegral_weightedAreaMeasure`). It is concentrated on `U` when `U` is measurable
(`TauCeti.ae_mem_weightedAreaMeasure`), and functions continuous on a measurable `U` are almost
everywhere strongly measurable for it (`TauCeti.aestronglyMeasurable_weightedAreaMeasure`). When
`w` is continuous and positive on `U`, Lebesgue measure on each compact subset of `U` is at most a
finite multiple of it (`TauCeti.exists_restrict_le_smul_weightedAreaMeasure`).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The weighted area measure `w(z) dA(z)` on a set `U ⊆ ℂ`, for a real weight `w`; negative
values of `w` count as `0`. -/
def weightedAreaMeasure (U : Set ℂ) (w : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict U).withDensity fun z ↦ ENNReal.ofReal (w z)

variable {U : Set ℂ} {w : ℂ → ℝ}

/-- The weighted area measure is Lebesgue measure on `U` with density `w`. -/
theorem weightedAreaMeasure_eq_withDensity :
    weightedAreaMeasure U w = (volume.restrict U).withDensity fun z ↦ ENNReal.ofReal (w z) :=
  (rfl)

/-- The integral of a function against the weighted area measure is the integral over `U` of the
function times the weight. -/
theorem lintegral_weightedAreaMeasure (hw : AEMeasurable w (volume.restrict U)) {f : ℂ → ℝ≥0∞} :
    ∫⁻ z, f z ∂weightedAreaMeasure U w = ∫⁻ z in U, ENNReal.ofReal (w z) * f z :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f

/-- The weighted area measure of a measurable set `A` is the integral of the weight over
`A ∩ U`. -/
theorem weightedAreaMeasure_apply {A : Set ℂ} (hA : MeasurableSet A) :
    weightedAreaMeasure U w A = ∫⁻ z in A ∩ U, ENNReal.ofReal (w z) := by
  rw [weightedAreaMeasure, withDensity_apply _ hA, Measure.restrict_restrict hA]

/-- A weighted area measure on a measurable set `U` is concentrated on `U`. -/
theorem ae_mem_weightedAreaMeasure (hU : MeasurableSet U) : ∀ᵐ x ∂weightedAreaMeasure U w, x ∈ U :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hU)

/-- A function continuous on a measurable set `U` is almost everywhere strongly measurable for the
weighted area measure on `U`, which is absolutely continuous with respect to Lebesgue measure on
`U`. -/
theorem aestronglyMeasurable_weightedAreaMeasure {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : ℂ → E} (hU : MeasurableSet U)
    (hf : ContinuousOn f U) : AEStronglyMeasurable f (weightedAreaMeasure U w) :=
  (hf.aestronglyMeasurable hU).mono_ac (withDensity_absolutelyContinuous _ _)

/-- **Lebesgue measure is dominated by a positive weight.** If `w` is continuous and positive on
`U`, Lebesgue measure on each compact subset `K` of `U` is at most a finite multiple of the
weighted area measure, by `MeasureTheory.Measure.exists_restrict_le_smul_withDensity_ofReal`. -/
theorem exists_restrict_le_smul_weightedAreaMeasure (hw : ContinuousOn w U)
    (hpos : ∀ z ∈ U, 0 < w z) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c ≠ ∞, volume.restrict K ≤ c • weightedAreaMeasure U w := by
  simpa [weightedAreaMeasure_eq_withDensity, Measure.restrict_restrict_of_subset hKU] using
    (volume.restrict U).exists_restrict_le_smul_withDensity_ofReal hK (hw.mono hKU)
      fun z hz ↦ hpos z (hKU hz)

end TauCeti
