/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import TauCeti.Topology.Algebra.GroupAction.Covering

/-!
# An orbit lift from a measurable section and its local finiteness

The constructor `OrbitLift.ofSection` uses a measurable section of the orbit map.
Sigma compactness of the group gives measurability of the orbit.

For a countable discrete stabilizer and a finite measure on the orbit,
the lifted measure is locally finite. This permits the use of continuous
test functions in the proof of invariance under the full group.
-/

public section

open Filter Set MeasureTheory MulAction Topology
open scoped Pointwise ENNReal

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {y : X}

variable [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (a : OrbitLift G y μ)
  [DiscreteTopology (stabilizer G y)] [Countable (stabilizer G y)]

omit [DiscreteTopology (stabilizer G y)] [Countable (stabilizer G y)]
  [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- Restrict a measurable section to the orbit. The values outside the orbit
do not enter the lift. -/
noncomputable def OrbitLift.ofSection [SigmaCompactSpace G] {σ : X → G}
    (hσ : Measurable σ) (hs : ∀ x ∈ orbit G y, σ x • y = x) (hy : μ (orbit G y)ᶜ = 0) :
    OrbitLift G y μ where
  sectionOn := fun x ↦ σ x
  measurable_sectionOn := hσ.comp measurable_subtypeVal
  sectionOn_smul x := hs x x.property
  measurableSet_orbit := by
    obtain ⟨K, hK, he⟩ := isSigmaCompact_range (show Continuous (fun g : G ↦ g • y) from
      continuous_id.smul continuous_const)
    rw [orbit, ← he]
    exact MeasurableSet.iUnion fun i ↦ (hK i).isClosed.measurableSet
  measure_compl_orbit := hy

section

omit [DiscreteTopology (stabilizer G y)] [Countable (stabilizer G y)]
  [BorelSpace G] [LocallyCompactSpace G] [T2Space G]

variable [SigmaCompactSpace G] {σ : X → G} (hσ : Measurable σ)
  (hs : ∀ x ∈ orbit G y, σ x • y = x) (hy : μ (orbit G y)ᶜ = 0)

omit [IsTopologicalGroup G] in
/-- The section of the lift agrees with the given section on the orbit. -/
@[simp] theorem OrbitLift.ofSection_sectionOn (x : orbit G y) :
    (OrbitLift.ofSection hσ hs hy).sectionOn x = σ x := by rfl

omit [IsTopologicalGroup G] in
/-- A point on the orbit keeps its given representative. -/
theorem OrbitLift.ofSection_repr_of_mem {x : X} (hx : x ∈ orbit G y) :
    (OrbitLift.ofSection hσ hs hy).repr x = σ x := by
  rw [OrbitLift.repr_of_mem _ hx, OrbitLift.ofSection_sectionOn]

end

/-- The lift of a finite measure through a countable discrete stabilizer is locally finite. -/
theorem OrbitLift.isLocallyFiniteMeasure_measure [IsFiniteMeasure μ] :
    IsLocallyFiniteMeasure a.measure := by
  constructor
  intro g
  obtain ⟨V, hv, hgv, hi⟩ := TauCeti.isLocallyInjective_smul_const (H := G) (y := y) g
  obtain ⟨K, hK, hg, hk⟩ := exists_compact_subset hv hgv
  have hm := (hK.image (show Continuous (fun g : G ↦ g • y) from
    continuous_id.smul continuous_const)).isClosed.measurableSet
  refine ⟨K, mem_interior_iff_mem_nhds.mp hg, ?_⟩
  rw [a.measure_eq_of_injOn hK.isClosed.measurableSet hm (hi.mono hk)
    (fun _ _ ↦ Iff.rfl)]
  exact measure_lt_top _ _

end MulAction
