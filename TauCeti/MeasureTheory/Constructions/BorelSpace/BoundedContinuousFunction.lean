/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Measurability from bounded continuous test functions

In a perfectly normal space whose Borel σ-algebra is countably generated, bounded continuous real
functions detect almost everywhere measurability. This covers pseudometrizable spaces.
-/

public section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace TauCeti

/-- A map `Z` into a perfectly normal space, for instance a pseudometrizable space, with a countably
generated Borel σ-algebra is almost everywhere measurable if and only if `f ∘ Z` is, for every
bounded continuous real function `f`. -/
theorem aemeasurable_iff_forall_boundedContinuousFunction {E : Type*} [TopologicalSpace E]
    [PerfectlyNormalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace.CountablyGenerated E] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Z : α → E} :
    AEMeasurable Z μ ↔ ∀ f : E →ᵇ ℝ, AEMeasurable (fun a ↦ f (Z a)) μ := by
  refine ⟨fun hZ f ↦ f.continuous.measurable.comp_aemeasurable hZ, fun h ↦ ?_⟩
  suffices hnull : NullMeasurable Z μ from hnull.aemeasurable
  refine measurable_of_isClosed (δ := NullMeasurableSpace α μ) fun F hF ↦ ?_
  -- The closed set `F` is the zero set of a continuous function with values in `[0, 1]`.
  obtain ⟨g, rfl, hg⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance F hF
  let f : E →ᵇ ℝ := .ofNormedAddCommGroup g g.continuous 1 fun x ↦ by
    rw [Real.norm_of_nonneg (hg x).1]
    exact (hg x).2
  exact (h f).nullMeasurableSet_preimage (measurableSet_singleton 0)

end TauCeti
