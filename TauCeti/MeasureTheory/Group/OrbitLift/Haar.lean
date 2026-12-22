/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Finite
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Haar measure from an orbit lift

For a discrete stabilizer, a nonzero invariant measure finite on compact sets lifts to
a Haar measure. A common section then gives proportionality on the orbit. In particular,
two invariant probabilities carried by the same orbit coincide.

## References

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Set MeasureTheory MulAction
open scoped NNReal ENNReal

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ ν : Measure X} {y : X}
  [SMulInvariantMeasure G X μ] [DiscreteTopology (stabilizer G y)]

/-- A nonzero invariant measure finite on compact sets lifts to a Haar measure. -/
theorem OrbitLift.isHaarMeasure [MeasurableSpace G] [BorelSpace G] [MeasurableSMul G X]
    [IsFiniteMeasureOnCompacts μ] [NeZero μ] (a : OrbitLift G y μ) : a.measure.IsHaarMeasure := by
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := a.isLocallyFiniteMeasure_measure
  have := a.neZero_measure
  have : a.measure.IsMulLeftInvariant :=
    ⟨fun g ↦ a.map_mul_left_eq_self (measurePreserving_smul g μ)⟩
  exact {}

/-- On an orbit with discrete stabilizer, any invariant measure is a multiple of a nonzero
invariant measure on that orbit if both measures are finite on compact sets. -/
theorem invariant_measure_eq_smul_of_orbit [@MeasurableSMul G X _ (borel G) _]
    [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] [NeZero ν] [SMulInvariantMeasure G X ν]
    (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    ∃ c : ℝ≥0, μ = c • ν := by
  by_cases h : μ = 0
  · exact ⟨0, by rw [h, zero_smul]⟩
  have : NeZero μ := ⟨h⟩
  borelize G
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y
    (continuous_id.smul continuous_const)
  let a : OrbitLift G y μ := OrbitLift.ofSection hσ hs hμ
  let b : OrbitLift G y ν := OrbitLift.ofSection hσ hs hν
  have ht : a.transversal = b.transversal := by
    ext g
    rw [a.mem_transversal, b.mem_transversal]
    unfold a b
    rw [OrbitLift.ofSection_repr_of_mem hσ hs hμ (mem_orbit y g),
      OrbitLift.ofSection_repr_of_mem hσ hs hν (mem_orbit y g)]
  have := a.isHaarMeasure
  have := b.isHaarMeasure
  have he := Measure.isMulLeftInvariant_eq_smul a.measure b.measure
  refine ⟨a.measure.haarScalarFactor b.measure, ?_⟩
  ext U hu
  have ha := a.measure_preimage_transversal 1 hu
  have hb := b.measure_preimage_transversal 1 hu
  rw [he, ht, smul_apply, hb] at ha
  simpa using ha.symm

/-- An orbit with discrete stabilizer carries at most one invariant probability. -/
theorem invariant_probability_unique_of_orbit [@MeasurableSMul G X _ (borel G) _]
    [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    μ = ν := by
  obtain ⟨c, hc⟩ := invariant_measure_eq_smul_of_orbit hμ hν
  have h : c = 1 := by
    have he := congrArg (fun m : Measure X ↦ m Set.univ) hc
    simpa [smul_apply] using he.symm
  rw [hc, h, one_smul]

end MulAction
