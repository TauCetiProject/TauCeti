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
public import Mathlib.Dynamics.Ergodic.Action.Basic
import TauCeti.MeasureTheory.Group.Orbit.Section
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Dynamics.Ergodic.Action.ConnectedOrbit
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

If a subgroup acts ergodically, an orbit of a larger subgroup with positive
measure is conull when the quotient map into the ambient space is a measurable
embedding. Pullback along this embedding preserves ergodicity for the smaller
subgroup. This statement needs no topology or invariance under the larger subgroup.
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

open MulAction

/-- Let `U ≤ K` and suppose that `U` acts ergodically. If the `K`-orbit of `x`
has positive measure and the map from its stabilizer quotient is a measurable
embedding, the pullback measure is ergodic for `U` and projects to `μ`. -/
theorem MeasurableEmbedding.measurePreserving_and_ergodicSMul_comap_ofQuotientStabilizer
    {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
    {μ : Measure X} {U K : Subgroup G} [ErgodicSMul U X μ] {x : X}
    [MeasurableSpace (K ⧸ stabilizer K x)]
    (hf : MeasurableEmbedding (ofQuotientStabilizer K x)) (hUK : U ≤ K)
    (ho : μ (orbit K x) ≠ 0) :
    MeasurePreserving (ofQuotientStabilizer K x) (μ.comap (ofQuotientStabilizer K x)) μ ∧
      ErgodicSMul (U.subgroupOf K) (K ⧸ stabilizer K x) (μ.comap (ofQuotientStabilizer K x)) := by
  have he : MeasurableSet (orbit K x) := by
    rw [← TauCeti.range_ofQuotientStabilizer]
    exact hf.measurableSet_range
  have hp := hf.measurePreserving_comap (μ := μ) (by
    rw [TauCeti.range_ofQuotientStabilizer]
    exact mem_ae_iff.mpr (measure_compl_orbit_eq_zero_of_le hUK he.nullMeasurableSet ho))
  refine ⟨hp, ?_⟩
  apply (hf.ergodicSMul_map_iff_of_surjective
    (Subgroup.subgroupOfEquivOfLe hUK).surjective (fun u y ↦ by
      simpa only [Subgroup.smul_def, Subgroup.subgroupOfEquivOfLe_apply_coe] using
        ofQuotientStabilizer_smul K x u.val y)).mp
  rwa [hp.map_eq]
