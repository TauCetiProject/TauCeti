/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.ContinuousMap.Stopped
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Measurability of random paths from their stopped paths

A random continuous path on `[0, 1]` in a pseudometrizable space is almost everywhere measurable
exactly when it is so when stopped at every time `a < 1`: it is the limit of these stopped paths as
`a` tends to `1`.
-/

public section

open MeasureTheory TopologicalSpace unitInterval

namespace TauCeti

/-- A random continuous path on `[0, 1]` is almost everywhere measurable if and only if the path
stopped at `a` is, for every `a < 1`. -/
theorem aemeasurable_iff_forall_aemeasurable_stopAt {E Ω : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [MeasurableSpace C(I, E)] [BorelSpace C(I, E)]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → C(I, E)} :
    AEMeasurable X μ ↔ ∀ a < 1, AEMeasurable (fun ω ↦ stopAt a (X ω)) μ := by
  refine ⟨fun h a _ ↦ (continuous_stopAt a).measurable.comp_aemeasurable h, fun h ↦ ?_⟩
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' I)
  exact aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ h _ (hu n).2)
    (.of_forall fun ω ↦ (tendsto_stopAt_nhds_one (X ω)).comp hlim)

end TauCeti
