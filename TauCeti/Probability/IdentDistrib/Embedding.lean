/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib

/-!
# Detecting equality in law through inducing maps

A topological inducing map between Borel spaces detects equality in distribution, even when
its range is not Borel. This allows laws to be compared in a completion and then transferred
back to the original space.
-/

public section

open MeasureTheory ProbabilityTheory Topology

/-- A topological inducing map between Borel spaces detects equality in distribution.
Its range need not be a Borel set. -/
theorem Topology.IsInducing.identDistrib_iff {E F Ω Ω' : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {u : E → F} (hu : IsInducing u)
    {f : Ω → E} {g : Ω' → E} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    IdentDistrib (u ∘ f) (u ∘ g) μ ν ↔ IdentDistrib f g μ ν := by
  borelize E F
  refine ⟨fun h ↦ ⟨hf, hg, ?_⟩, fun h ↦ h.comp hu.continuous.measurable⟩
  ext s hs
  rw [hu.eq_induced, borel_comap, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  simpa only [Measure.map_apply_of_aemeasurable hf (hu.continuous.measurable ht),
    Measure.map_apply_of_aemeasurable hg (hu.continuous.measurable ht),
    Set.preimage_comp] using h.measure_mem_eq ht

