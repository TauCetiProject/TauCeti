/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Topology.LimUnder

/-!
# Backward limits of adapted processes

For a process indexed by a countable linear order, the limit as time tends to `−∞` only involves
arbitrarily early times. The limit `limUnder atBot (f · ω)` of a strongly adapted process with
values in a nonempty completely metrizable space, with its junk value where the limit does not
exist, is therefore measurable for the tail σ-algebra `⨅ i, ℱ i`
(`MeasureTheory.StronglyAdapted.stronglyMeasurable_limUnder_atBot`).
-/

public section

open Filter

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [Countable ι] [Nonempty ι]
  {ℱ : Filtration ι m} {f : ι → Ω → E} [TopologicalSpace E]

/-- On a countable time set, the limit `limUnder atBot (f · ω)` of a strongly adapted process with
values in a nonempty completely metrizable space as time tends to `−∞`, with its junk value where
the limit does not exist, is measurable for the tail σ-algebra `⨅ i, ℱ i`. -/
theorem StronglyAdapted.stronglyMeasurable_limUnder_atBot [Nonempty E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] (hf : StronglyAdapted ℱ f) :
    StronglyMeasurable[⨅ i, ℱ i] (fun ω ↦ limUnder atBot (f · ω)) := by
  -- Before time `i` the process is `ℱ i`-measurable, and only those times matter at `−∞`.
  have h (i : ι) : StronglyMeasurable[ℱ i] (fun ω ↦ limUnder atBot (f · ω)) := by
    have heq : (fun ω ↦ limUnder atBot (f · ω)) =
        fun ω ↦ limUnder atBot (fun j ↦ f (min j i) ω) :=
      funext fun ω ↦ limUnder_congr ((eventually_le_atBot i).mono fun j hj ↦ by
        simp only [min_eq_left hj])
    rw [heq]
    let : MeasurableSpace Ω := ℱ i
    exact StronglyMeasurable.limUnder fun j ↦ (hf (min j i)).mono (ℱ.mono (min_le_right j i))
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  borelize E
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨fun s hs ↦ ?_, (h i).isSeparable_range⟩
  exact MeasurableSpace.measurableSet_iInf.2 fun j ↦ (h j).measurable hs

end MeasureTheory
