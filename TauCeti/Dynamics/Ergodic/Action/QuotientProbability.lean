/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Invariant probabilities on stabilizer quotients

An invariant probability carried by an orbit lifts to the quotient by the
point stabilizer. The orbit can fail to be closed. This is the measure
transfer step before the closed orbit argument in Ratner's theorem.
-/

public section

open MeasureTheory Set

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] {μ : Measure X}

variable {y : X} [MeasurableSpace (G ⧸ stabilizer G y)]
  [BorelSpace (G ⧸ stabilizer G y)]

/-- If the orbit map at `y` is continuous, the map from the quotient by the stabilizer
of `y` to the ambient space is a measurable embedding. -/
theorem measurableEmbedding_ofQuotientStabilizer (hc : Continuous (fun g : G ↦ g • y)) :
    MeasurableEmbedding (ofQuotientStabilizer G y) := by
  have hq := TauCeti.continuous_ofQuotientStabilizer G y hc
  have := T2Space.of_injective_continuous (injective_ofQuotientStabilizer G y) hq
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace (G ⧸ stabilizer G y)
  exact hq.measurableEmbedding (injective_ofQuotientStabilizer G y)

/-- An invariant probability on an orbit gives an invariant probability
on the quotient by the point stabilizer. The orbit map preserves these measures
even when the orbit is not closed. -/
theorem exists_quotient_probability_of_orbit [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] (hc : Continuous (fun g : G ↦ g • y))
    (hy : μ (orbit G y)ᶜ = 0) :
    ∃ ν : Measure (G ⧸ stabilizer G y), IsProbabilityMeasure ν ∧
      SMulInvariantMeasure G (G ⧸ stabilizer G y) ν ∧
      MeasurePreserving (ofQuotientStabilizer G y) ν μ := by
  have hf := measurableEmbedding_ofQuotientStabilizer hc
  have hr : Set.range (ofQuotientStabilizer G y) = orbit G y := by
    rw [TauCeti.range_eq_orbit (ofQuotientStabilizer_smul G y), ofQuotientStabilizer_mk, one_smul]
  obtain ⟨ν, hi, hp⟩ := (hf.exists_smulInvariantMeasure_measurePreserving_iff
    (ν := μ) (ofQuotientStabilizer_smul G y)).mpr (by rw [hr]; exact hy)
  have : IsProbabilityMeasure (ν.map (ofQuotientStabilizer G y)) := by
    rw [hp.map_eq]
    infer_instance
  exact ⟨ν, Measure.isProbabilityMeasure_of_map hp.measurable.aemeasurable, hi, hp⟩

end MulAction
