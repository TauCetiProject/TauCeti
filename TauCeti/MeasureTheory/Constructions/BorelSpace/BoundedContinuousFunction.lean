/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Measurability from bounded continuous test functions

In a pseudometrizable space whose Borel σ-algebra is countably generated, bounded continuous real
functions detect almost everywhere measurability.
-/

public section

open MeasureTheory Set Metric TopologicalSpace
open scoped BoundedContinuousFunction

namespace TauCeti

/-- A map `Z` into a pseudometrizable space with a countably generated Borel σ-algebra is almost
everywhere measurable if and only if `f ∘ Z` is, for every bounded continuous real function `f`. -/
theorem aemeasurable_iff_forall_boundedContinuousFunction {E : Type*} [TopologicalSpace E]
    [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace.CountablyGenerated E] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Z : α → E} :
    AEMeasurable Z μ ↔ ∀ f : E →ᵇ ℝ, AEMeasurable (fun a ↦ f (Z a)) μ := by
  refine ⟨fun hZ f ↦ f.continuous.measurable.comp_aemeasurable hZ, fun h ↦ ?_⟩
  let _ := pseudoMetrizableSpacePseudoMetric E
  suffices hnull : NullMeasurable Z μ from hnull.aemeasurable
  refine measurable_of_isClosed' (δ := NullMeasurableSpace α μ) fun F hF hne _ ↦ ?_
  -- The closed set `F` is the zero set of the truncated distance to `F`.
  let g : E →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ min (infDist x F) 1) (by fun_prop) 1
    fun x ↦ by simp [abs_of_nonneg (le_min (infDist_nonneg (x := x) (s := F)) zero_le_one)]
  have hg : F = g ⁻¹' {0} := by
    ext x
    have h1 : min (infDist x F) 1 = 0 ↔ infDist x F = 0 := by
      grind [infDist_nonneg (x := x) (s := F)]
    simp [g, h1, hF.mem_iff_infDist_zero hne]
  rw [hg]
  exact (h g).nullMeasurableSet_preimage (measurableSet_singleton 0)

end TauCeti
