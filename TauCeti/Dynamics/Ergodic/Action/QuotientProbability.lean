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
public import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.Dynamics.Ergodic.Action.Map
import TauCeti.GroupTheory.GroupAction.Quotient.Basic

/-!
# Invariant measures on stabilizer quotients

Let a Polish group `G` act on a Hausdorff space `X`. Give `X` and the quotient
by the stabilizer of `y : X` their Borel σ-algebras. Assume that the orbit map
`g ↦ g • y` is continuous.

An invariant measure carried by the orbit of `y` lifts to an invariant measure
on the quotient. The orbit need not be closed. This is the measure transfer
step before the closed orbit argument in Ratner's theorem.
-/

public section

open MeasureTheory Set

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] {μ : Measure X}

variable {y : X} [MeasurableSpace (G ⧸ stabilizer G y)]
  [BorelSpace (G ⧸ stabilizer G y)]

/-- If the orbit map at `y` is continuous, an invariant measure carried by the orbit
of `y` lifts to an invariant measure on the quotient by the stabilizer of `y`.
The induced map from the quotient to `X` preserves these measures. -/
theorem exists_smulInvariantMeasure_measurePreserving_ofQuotientStabilizer
    [SMulInvariantMeasure G X μ] (hc : Continuous (fun g : G ↦ g • y))
    (hy : μ (orbit G y)ᶜ = 0) :
    ∃ ν : Measure (G ⧸ stabilizer G y),
      SMulInvariantMeasure G (G ⧸ stabilizer G y) ν ∧
      MeasurePreserving (ofQuotientStabilizer G y) ν μ := by
  have hf := measurableEmbedding_ofQuotientStabilizer hc
  have hr : Set.range (ofQuotientStabilizer G y) = orbit G y := by
    rw [TauCeti.range_eq_orbit (ofQuotientStabilizer_smul G y), ofQuotientStabilizer_mk, one_smul]
  exact (hf.exists_smulInvariantMeasure_measurePreserving_iff
    (ν := μ) (ofQuotientStabilizer_smul G y)).mpr (by rw [hr]; exact hy)

/-- If the orbit map at `y` is continuous, an invariant probability carried by the orbit
of `y` lifts to an invariant probability on the quotient by the stabilizer of `y`.
The induced map from the quotient to `X` preserves these measures even if the orbit
is not closed. -/
theorem exists_isProbabilityMeasure_measurePreserving_ofQuotientStabilizer
    [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G X μ] (hc : Continuous (fun g : G ↦ g • y))
    (hy : μ (orbit G y)ᶜ = 0) :
    ∃ ν : Measure (G ⧸ stabilizer G y), IsProbabilityMeasure ν ∧
      SMulInvariantMeasure G (G ⧸ stabilizer G y) ν ∧
      MeasurePreserving (ofQuotientStabilizer G y) ν μ := by
  obtain ⟨ν, hi, hp⟩ := exists_smulInvariantMeasure_measurePreserving_ofQuotientStabilizer hc hy
  have : IsProbabilityMeasure (ν.map (ofQuotientStabilizer G y)) := by
    rw [hp.map_eq]
    infer_instance
  exact ⟨ν, Measure.isProbabilityMeasure_of_map hp.measurable.aemeasurable, hi, hp⟩

end MulAction
