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
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Invariance from a normal subgroup and a stabilizer

Lift a probability on a single group orbit to a locally finite measure on
the group. The point stabilizer acts on the right and preserves the lift.
A normal subgroup that preserves the probability acts on the right by a
scale factor. If these two subgroups generate a dense subgroup, every left
translation scales the lift and preserves the original probability.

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
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Let a probability measure be carried by the orbit of y with discrete stabilizer.
If a normal subgroup N preserves it and N together with the stabilizer generates
a dense subgroup, then all of G preserves it. -/
theorem smulInvariantMeasure_of_dense_sup_stabilizer
    {N : Subgroup G} [N.Normal] [LocallyCompactSpace N] [SMulInvariantMeasure N X μ]
    {y : X} [DiscreteTopology (stabilizer G y)] (hy : μ (orbit G y)ᶜ = 0)
    (hd : Dense ((N ⊔ stabilizer G y : Subgroup G) : Set G)) :
    SMulInvariantMeasure G X μ := by
  borelize G
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have hc : Continuous (fun g : G ↦ g • y) := continuous_id.smul continuous_const
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y hc
  let a : OrbitLift G y μ := OrbitLift.ofSection hc hσ hs hy
  have := a.isLocallyFiniteMeasure_measure hc
  have := a.neZero_measure
  have : SMulInvariantMeasure N G a.measure := by
    constructor
    intro n s hs
    have he := a.map_mul_left_eq_self (g := n.val)
      (fun _ ht ↦ SMulInvariantMeasure.measure_preimage_smul n ht)
    exact (MeasurePreserving.mk (measurable_const_mul n.val) he).measure_preimage
      hs.nullMeasurableSet
  have hr : ∀ g ∈ (N ⊔ stabilizer G y : Subgroup G), ∃ c : ℝ≥0, a.measure.map (· * g) =
      c • a.measure := by
    intro g hg
    obtain ⟨n, hn, s, hs, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    let b : N := ⟨n, hn⟩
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
  exact (a.measurePreserving_of_map_mul_left he).measure_preimage hs.nullMeasurableSet

end MulAction
