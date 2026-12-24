/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily

/-!
# Mixed norms with a finite probability index

Taking an `Lᵖ` average over a finite probability space and then the same `Lᵖ` seminorm over an
arbitrary measure space costs at most the largest coordinate seminorm. Finite sums allow this
estimate without any σ-finiteness assumption on the second measure.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace MeasureTheory.Measure

/-- A finite probability average of `Lᵖ` functions is bounded in the mixed `Lᵖ(Lᵖ)` seminorm
by the largest coordinate seminorm, on an arbitrary measure space `(Ω, μ)`. The values and
seminorms may be infinite; no measurability premise is needed. -/
theorem eLpNorm_eLpNorm_finite_le_iSup {Ω ι ε : Type*} [MeasurableSpace Ω]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ε] [ContinuousENorm ε] (σ : Measure ι) {μ : Measure Ω}
    [IsProbabilityMeasure σ] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (f : ι → Ω → ε) :
    eLpNorm (fun ω ↦ eLpNorm (fun i ↦ f i ω) p σ) p μ ≤ ⨆ i, eLpNorm (f i) p μ := by
  by_cases htop : (⨆ i, eLpNorm (f i) p μ) = ∞
  · simp [htop]
  have hf (i) : AEStronglyMeasurable (f i) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top htop (le_iSup (fun j ↦ eLpNorm (f j) p μ) i))
  refine eLpNorm_le_of_lintegral_rpow_le hp₀ hp
    (TauCeti.aemeasurable_eLpNorm_finite f hf hp₀ hp).aestronglyMeasurable ?_
  simp_rw [eNorm_eq_self]
  rw [TauCeti.lintegral_eLpNorm_finite_rpow f hf hp₀ hp]
  exact lintegral_le_const (.of_forall fun i ↦ ENNReal.rpow_le_rpow
    (le_iSup (fun j ↦ eLpNorm (f j) p μ) i) ENNReal.toReal_nonneg)

end MeasureTheory.Measure
