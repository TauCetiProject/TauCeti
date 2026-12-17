/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.Algebra.GroupAction.Stabilizer

/-!
# Injective orbit charts and local finiteness of the lift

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
  full := hy

/-- The lift is locally finite, since each injective compact chart has
mass at most the total mass of the original measure. -/
theorem OrbitLift.isLocallyFiniteMeasure [IsFiniteMeasure μ] :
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
