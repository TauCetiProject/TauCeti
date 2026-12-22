/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.LimitAtBot
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Backward limits of adapted processes

For a process indexed by a countable linear order, the limit as time tends to `−∞` only involves
arbitrarily early times. The limit `limUnder atBot (f · ω)` of a strongly adapted process with
values in a nonempty completely metrizable space, with its junk value where the limit does not
exist, is strongly measurable at every level of the filtration
(`MeasureTheory.StronglyAdapted.stronglyMeasurable_limUnder_atBot`), and therefore measurable for
the tail σ-algebra `⨅ i, ℱ i`
(`MeasureTheory.StronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot`).
-/

public section

open Filter

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [Countable ι] [Nonempty ι]
  {ℱ : Filtration ι m} {f : ι → Ω → E} [TopologicalSpace E]

/-- On a countable time set, the limit `limUnder atBot (f · ω)` of a strongly adapted process with
values in a nonempty completely metrizable space as time tends to `−∞`, with its junk value where
the limit does not exist, is measurable for the tail σ-algebra `⨅ i, ℱ i`. -/
theorem StronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot [Nonempty E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] (hf : StronglyAdapted ℱ f) :
    StronglyMeasurable[⨅ i, ℱ i] (fun ω ↦ limUnder atBot (f · ω)) :=
  stronglyMeasurable_iInf_iff.2 hf.stronglyMeasurable_limUnder_atBot

end MeasureTheory
