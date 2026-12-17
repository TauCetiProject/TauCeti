/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.OrbitLift
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.Algebra.GroupAction.Stabilizer

/-!
# Injective orbit charts and local finiteness of the lift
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
