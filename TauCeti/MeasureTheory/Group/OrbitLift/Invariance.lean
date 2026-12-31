/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Finite
import TauCeti.MeasureTheory.Group.ModularCharacter.Normal
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.OrbitSection
import TauCeti.MeasureTheory.Group.RelativeInvariant.Left
import TauCeti.MeasureTheory.Group.Translation.Stabilizer
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Invariance from a normal subgroup and a stabilizer

Take a second-countable locally compact group and a continuous orbit map into a
Hausdorff space with its Borel sigma algebra. Lift a nonzero finite measure on the
orbit to a locally finite measure on the group. The discrete point stabilizer acts
on the right and preserves the lift. If a normal subgroup preserves the orbit measure,
its closure preserves the lift on the left and acts on the right by a scale factor.
If the normal subgroup and the stabilizer generate a dense subgroup, every left
translation scales the lift and preserves the original measure.

## References

G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), Lemmas 10.1–10.2 and the proof in §10, pp. 386–387.
-/

public section

open MeasureTheory Set MulAction Topology
open scoped ENNReal NNReal

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Let a second-countable locally compact group act on a Hausdorff space with its Borel
sigma algebra. Let a finite measure be carried by an orbit with continuous orbit map and
discrete stabilizer. If a normal subgroup `N` preserves this measure and generates a dense
subgroup together with the stabilizer, then the whole group preserves the measure. -/
theorem smulInvariantMeasure_of_dense_sup_stabilizer
    {N : Subgroup G} [N.Normal] [SMulInvariantMeasure N X μ]
    {y : X} [DiscreteTopology (stabilizer G y)] (hc : Continuous (fun g : G ↦ g • y))
    (hy : μ (orbit G y)ᶜ = 0)
    (hd : Dense ((N ⊔ stabilizer G y : Subgroup G) : Set G)) :
    SMulInvariantMeasure G X μ := by
  by_cases h0 : μ = 0
  · subst μ
    exact ⟨by simp⟩
  have : NeZero μ := ⟨h0⟩
  have := ContinuousAt.t2Space_of_discreteTopology_stabilizer hc.continuousAt
  borelize G
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y hc
  let a : OrbitLift G y μ := OrbitLift.ofSection hc hσ hs hy
  have := a.isLocallyFiniteMeasure_measure hc
  have := a.neZero_measure
  have : SMulInvariantMeasure N G a.measure := by
    constructor
    intro n s hs
    have he := a.map_mul_left_eq_self (measurable_const_mul n.val)
      (fun _ ht ↦ SMulInvariantMeasure.measure_preimage_smul n ht)
    exact Measure.measure_preimage_of_map_eq_self he (measurable_const_mul n.val).aemeasurable
      hs.nullMeasurableSet
  have : N.topologicalClosure.Normal := Subgroup.is_normal_topologicalClosure N
  have : LocallyCompactSpace N.topologicalClosure :=
    N.isClosed_topologicalClosure.locallyCompactSpace
  have : SMulInvariantMeasure N.topologicalClosure G a.measure :=
    SMulInvariantMeasure.topologicalClosure
  have hr : ∀ g ∈ (N ⊔ stabilizer G y : Subgroup G), ∃ c : ℝ≥0, a.measure.map (· * g) =
      c • a.measure := by
    intro g hg
    obtain ⟨n, hn, s, hs, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    let b : N.topologicalClosure := ⟨n, N.le_topologicalClosure hn⟩
    refine ⟨Measure.modularCharacter b, ?_⟩
    calc
      _ = (a.measure.map (· * b.val)).map (· * s) :=
        a.measure.map_mul_right_mul b.val s
      _ = _ := by
        rw [Measure.map_right_mul_eq_modularCharacter_smul_of_normal a.measure b,
          Measure.map_smul _ (measurable_mul_const s).aemeasurable,
          a.map_mul_right_eq_self ⟨s, hs⟩]
  constructor
  intro g s hs
  obtain ⟨r, he⟩ := exists_map_mul_left_eq_smul_of_dense hd hr g
  exact Measure.measure_preimage_of_map_eq_self
    (a.map_smul_eq_self_of_map_mul_left hc.measurable (measurable_const_mul g) he)
    (a.aemeasurable_const_smul hc.measurable (measurable_const_mul g)) hs.nullMeasurableSet

end MulAction
