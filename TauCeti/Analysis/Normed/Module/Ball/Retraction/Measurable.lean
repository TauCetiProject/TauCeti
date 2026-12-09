/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Measurability of the radial retraction

If a radius `r` and a vector `f` depend (almost everywhere) strongly measurably on a parameter,
then so does the radial retraction `TauCeti.radialRetraction (r x) (f x)` of `f x` onto the
closed ball of radius `r x`. No sign condition on the radius is needed. This truncates random
vectors at a random radius, for instance at the running maximum of a process.

## Main results

* `MeasureTheory.StronglyMeasurable.radialRetraction`: strong measurability.
* `MeasureTheory.AEStronglyMeasurable.radialRetraction`: almost everywhere strong measurability.
-/

public section

namespace MeasureTheory

variable {α E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace α}
  {r : α → ℝ} {f : α → E}

/-- The radial retraction of a strongly measurable vector onto the closed ball of a strongly
measurable radius is strongly measurable. -/
theorem StronglyMeasurable.radialRetraction (hr : StronglyMeasurable r)
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun x ↦ TauCeti.radialRetraction (r x) (f x) := by
  simp_rw [TauCeti.radialRetraction_def]
  exact (measurable_const.min (hr.measurable.div hf.norm.measurable)).stronglyMeasurable.smul hf

/-- The radial retraction of an almost everywhere strongly measurable vector onto the closed ball
of an almost everywhere strongly measurable radius is almost everywhere strongly measurable. -/
theorem AEStronglyMeasurable.radialRetraction {μ : Measure α} (hr : AEStronglyMeasurable r μ)
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x ↦ TauCeti.radialRetraction (r x) (f x)) μ := by
  simp_rw [TauCeti.radialRetraction_def]
  exact (aemeasurable_const.min
    (hr.aemeasurable.div hf.norm.aemeasurable)).aestronglyMeasurable.smul hf

end MeasureTheory
