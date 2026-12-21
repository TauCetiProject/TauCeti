/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Finite
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Haar measure from an orbit lift

A measurable section gives a fundamental domain for the right action of the stabilizer.
For a discrete stabilizer, the lift of a nonzero finite invariant measure is a Haar measure.
Two invariant probabilities on the same orbit give proportional Haar measures. They agree
on the common transversal, so the probabilities coincide.

## References

For the orbit measure argument see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Set MeasureTheory MulAction
open scoped ENNReal

namespace MulAction

/-- The transversal meets each orbit of the right action of the
stabilizer in exactly one point. -/
theorem OrbitLift.isFundamentalDomain_transversal {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableEq G] [MeasurableSpace X] [MulAction G X]
    [MeasurableSMul G X] {y : X} {μ : Measure X} (a : OrbitLift G y μ) (m : Measure G) :
    IsFundamentalDomain (stabilizer G y).op a.transversal m := by
  apply IsFundamentalDomain.mk' a.measurableSet_transversal.nullMeasurableSet
  intro g
  have hk : g⁻¹ * a.repr (g • y) ∈ stabilizer G y := by
    rw [mem_stabilizer_iff, mul_smul, a.repr_smul _ ⟨g, rfl⟩, inv_smul_smul]
  have h (k : (stabilizer G y).op) :
      k • g ∈ a.transversal ↔ k.val.unop = g⁻¹ * a.repr (g • y) := by
    have he : k.val.unop • y = y := k.property
    rw [a.mem_transversal]
    change a.repr ((g * k.val.unop) • y) = g * k.val.unop ↔ _
    rw [mul_smul, he, eq_inv_mul_iff_mul_eq, eq_comm]
  exact ⟨⟨MulOpposite.op _, hk⟩, (h _).mpr rfl,
    fun k hkg ↦ Subtype.ext (MulOpposite.unop_injective ((h k).mp hkg))⟩

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ ν : Measure X} {y : X}
  [SMulInvariantMeasure G X μ] [DiscreteTopology (stabilizer G y)]

/-- Counting all lifts of a nonzero finite invariant measure gives a Haar measure. -/
theorem OrbitLift.isHaarMeasure [MeasurableSpace G] [BorelSpace G]
    [IsFiniteMeasure μ] [NeZero μ] (a : OrbitLift G y μ) : a.measure.IsHaarMeasure := by
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := a.isLocallyFiniteMeasure_measure
  have := a.neZero_measure
  have : a.measure.IsMulLeftInvariant :=
    ⟨fun g ↦ a.map_mul_left_eq_self (measurePreserving_smul g μ)⟩
  exact {}

/-- An orbit with discrete stabilizer carries at most one invariant probability. -/
theorem invariant_probability_unique_of_orbit [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X ν] (hμ : μ (orbit G y)ᶜ = 0) (hν : ν (orbit G y)ᶜ = 0) :
    μ = ν := by
  borelize G
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y
    (continuous_id.smul continuous_const)
  let a : OrbitLift G y μ := OrbitLift.ofSection hσ hs hμ
  let b : OrbitLift G y ν :=
    ⟨a.sectionOn, a.measurable_sectionOn, a.sectionOn_smul, a.measurableSet_orbit, hν⟩
  have ht : a.transversal = b.transversal := by
    ext g
    rw [a.mem_transversal, b.mem_transversal, a.repr_of_mem (mem_orbit y g),
      b.repr_of_mem (mem_orbit y g)]
  have := a.isHaarMeasure
  have := b.isHaarMeasure
  have he := Measure.isMulLeftInvariant_eq_smul a.measure b.measure
  let c := a.measure.haarScalarFactor b.measure
  have hc : (c : ℝ≥0∞) = 1 := by
    have hh := a.measure_transversal
    rw [he, ht, smul_apply,
      b.measure_transversal, measure_univ, measure_univ] at hh
    simpa [c] using hh
  ext U hu
  have ha := a.measure_preimage_transversal 1 hu
  have hb := b.measure_preimage_transversal 1 hu
  rw [he, ht, smul_apply, hb] at ha
  simpa [← show c = a.measure.haarScalarFactor b.measure from rfl, hc] using ha.symm

end MulAction
