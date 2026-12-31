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

/-- If `s` is a.e.-strongly measurable for the measure with density `f`, then `f • s` is
a.e.-strongly measurable for the reference measure. The density may be infinite, and `f • s` is `0`
by convention where it is. -/
theorem AEStronglyMeasurableSection.toReal_smul_of_withDensity {f : B → ℝ≥0∞} (hf : Measurable f)
    (hs : AEStronglyMeasurableSection ℝ F (μ.withDensity f) s) :
    AEStronglyMeasurableSection ℝ F μ (fun x ↦ (f x).toReal • s x) := by
  have hs' : AEStronglyMeasurableSection ℝ F (μ.withDensity fun x ↦ ((f x).toNNReal : ℝ≥0∞)) s :=
    hs.mono_measure (withDensity_mono (ae_of_all _ fun _ ↦ ENNReal.coe_toNNReal_le_self))
  refine .mk fun e _ ↦ ?_
  have h := hs'.aestronglyMeasurable_continuousLinearMapAt e
  rw [restrict_withDensity e.open_baseSet.measurableSet,
    aestronglyMeasurable_withDensity_iff hf.ennreal_toNNReal] at h
  refine h.congr (.of_forall fun x ↦ ?_)
  simp only [map_smul, ENNReal.coe_toNNReal_eq_toReal]

end TauCeti
