/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measurable sections and measures with densities

A section `s` of a vector bundle that is a.e.-strongly measurable
(`TauCeti.AEStronglyMeasurableSection`) for the measure with density `f` becomes measurable for the
reference measure after multiplication by `f`
(`TauCeti.AEStronglyMeasurableSection.toReal_smul_of_withDensity`): where `f` vanishes nothing is
known about `s`, but `f • s` vanishes there. This is what makes the density of a vector-valued
measure along a second measure a measurable section.
-/

public section

open Bundle MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {B F : Type*} [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {μ : Measure B} {s : ∀ x, E x}

/-- If `s` is a.e.-strongly measurable for the measure with a.e. finite density `f`, then `f • s` is
a.e.-strongly measurable for the reference measure. -/
theorem AEStronglyMeasurableSection.toReal_smul_of_withDensity {f : B → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ᵐ x ∂μ, f x < ∞) (hs : AEStronglyMeasurableSection ℝ F (μ.withDensity f) s) :
    AEStronglyMeasurableSection ℝ F μ (fun x ↦ (f x).toReal • s x) := by
  refine .mk fun e _ ↦ ?_
  have h := hs.aestronglyMeasurable_continuousLinearMapAt e
  have hfin' : ∀ᵐ x ∂μ.restrict e.baseSet, ((f x).toNNReal : ℝ≥0∞) = f x :=
    ae_restrict_of_ae (hfin.mono fun x hx ↦ ENNReal.coe_toNNReal hx.ne)
  rw [restrict_withDensity e.open_baseSet.measurableSet, ← withDensity_congr_ae hfin',
    aestronglyMeasurable_withDensity_iff hf.ennreal_toNNReal] at h
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [map_smul, ENNReal.coe_toNNReal_eq_toReal]

end TauCeti
