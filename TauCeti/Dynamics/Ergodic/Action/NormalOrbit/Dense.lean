/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.OrbitLiftFinite
import TauCeti.MeasureTheory.Group.NormalModular
import TauCeti.MeasureTheory.Group.RelativeInvariant.Left
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Invariance under the closure of a normal orbit

Lift a probability on a single group orbit to a locally finite measure on
the group. The point stabilizer acts on the right and preserves the lift.
A normal subgroup that preserves the probability acts on the right by a
scale factor. If these two subgroups generate a dense subgroup, every left
translation scales the lift and preserves the original probability.
-/

public section

open MeasureTheory Set MulAction Topology
open scoped ENNReal NNReal

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A normal subgroup that preserves the probability and generates
a dense subgroup with the stabilizer gives full group invariance. -/
theorem smulInvariantMeasure_of_dense_sup_stabilizer
    {N : Subgroup G} [N.Normal] [LocallyCompactSpace N] [SMulInvariantMeasure N X μ]
    {y : X} [DiscreteTopology (stabilizer G y)] (hy : μ (orbit G y)ᶜ = 0)
    (hd : Dense ((N ⊔ stabilizer G y : Subgroup G) : Set G)) :
    SMulInvariantMeasure G X μ := by
  borelize G
  have : SecondCountableTopology (stabilizer G y) :=
    inferInstanceAs (SecondCountableTopology (stabilizer G y : Set G))
  have : Countable (stabilizer G y) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  obtain ⟨σ, hσ, hs⟩ := TauCeti.exists_measurable_orbit_section G y
    (continuous_id.smul continuous_const)
  let a : OrbitLift G y μ := ⟨σ, hσ, hs, hy⟩
  have := a.isLocallyFiniteMeasure
  have := a.neZero
  have : SMulInvariantMeasure N G a.measure := by
    constructor
    intro n s hs
    have he := a.map_mul_left (g := n.val) (measurePreserving_smul n μ)
    exact (MeasurePreserving.mk (measurable_const_mul n.val) he).measure_preimage
      hs.nullMeasurableSet
  have hr : ∀ g ∈ (N ⊔ stabilizer G y : Subgroup G), ∃ c : ℝ≥0, a.measure.map (· * g) =
      c • a.measure := by
    intro g hg
    obtain ⟨n, hn, s, hs, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    let b : N := ⟨n, hn⟩
    refine ⟨Measure.modularCharacter b, ?_⟩
    calc
      _ = (a.measure.map (· * b.val)).map (· * s) := by
        rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _)]
        simp only [Function.comp_def, mul_assoc, b]
      _ = _ := by
        rw [map_mul_right_of_normal a.measure b,
          Measure.map_smul _ (measurable_mul_const s).aemeasurable,
          a.map_mul_right ⟨s, hs⟩, ENNReal.smul_def]
  constructor
  intro g s hs
  obtain ⟨r, he⟩ := exists_map_mul_left_eq_smul_of_dense hd hr g
  exact (a.measurePreserving_of_map_mul_left he).measure_preimage hs.nullMeasurableSet

end MulAction
