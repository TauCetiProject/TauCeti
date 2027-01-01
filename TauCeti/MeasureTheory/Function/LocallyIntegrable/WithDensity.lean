/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Local integrability for a measure weighted by a real function

Let `w` be a real function, almost everywhere strongly measurable for a measure `μ`. A function `f`
is locally integrable for the measure `|w| μ` exactly if `w f` is for `μ`. No measurability of `f`
is assumed. For a locally integrable function `f` with values in any space with a continuous
extended norm, the measure `‖f‖ μ` is locally finite. The statement for integrability is
`TauCeti.MeasureTheory.integrable_withDensity_eNorm_iff_integrable_smul`.

## Main results

* `TauCeti.MeasureTheory.locallyIntegrable_withDensity_eNorm_iff_locallyIntegrable_smul`: local
  integrability for `|w| μ`.
* `MeasureTheory.LocallyIntegrable.isLocallyFiniteMeasure_withDensity_eNorm`: the measure `‖f‖ μ` of
  a locally integrable function `f` is locally finite.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti.MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {w : X → ℝ} {f : X → E}

/-- A function `f` is locally integrable for `|w| μ` exactly if `w f` is locally integrable for
`μ`. -/
theorem locallyIntegrable_withDensity_eNorm_iff_locallyIntegrable_smul [TopologicalSpace X]
    [OpensMeasurableSpace X] (hw : AEStronglyMeasurable w μ) :
    LocallyIntegrable f (μ.withDensity fun x ↦ ‖w x‖ₑ) ↔
      LocallyIntegrable (fun x ↦ w x • f x) μ := by
  have key {U : Set X} (hU : IsOpen U) : IntegrableOn f U (μ.withDensity fun x ↦ ‖w x‖ₑ) ↔
      IntegrableOn (fun x ↦ w x • f x) U μ := by
    rw [IntegrableOn, restrict_withDensity hU.measurableSet,
      integrable_withDensity_eNorm_iff_integrable_smul hw.restrict, IntegrableOn]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩ <;>
  · rintro ⟨s, hs, hfs⟩
    obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
    refine ⟨U, hU.mem_nhds hxU, ?_⟩
    first
    | exact (key hU).1 (hfs.mono_set hUs)
    | exact (key hU).2 (hfs.mono_set hUs)

/-- If `f` is locally integrable for `μ`, then the measure `‖f‖ μ` is locally finite. The measure
`μ` itself need not be. -/
theorem _root_.MeasureTheory.LocallyIntegrable.isLocallyFiniteMeasure_withDensity_eNorm
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace X]
    [OpensMeasurableSpace X] {f : X → ε} (hf : LocallyIntegrable f μ) :
    IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ‖f x‖ₑ) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs, hfs⟩ := hf x
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 hs
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  rw [withDensity_apply _ hU.measurableSet]
  exact (hfs.mono_set hUs).2

end TauCeti.MeasureTheory
