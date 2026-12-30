/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitLift.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Topology.Algebra.GroupAction.Covering

/-!
# An orbit lift from a measurable section and its local finiteness

The constructor `OrbitLift.ofSection` uses a measurable section of the orbit map.
A continuous orbit map from a sigma compact group has measurable range in a
Hausdorff space with measurable open sets.

Let `G` be locally compact. If the orbit map at the chosen point is continuous and its
stabilizer is discrete, a measure finite on compact sets lifts to a locally finite measure.
This permits the use of continuous test functions to prove invariance under the full group.
-/

public section

open Filter Set MeasureTheory MulAction Topology
open scoped Pointwise ENNReal

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {y : X}

variable [TopologicalSpace X] [T2Space X]

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} (a : OrbitLift G y μ)
  [DiscreteTopology (stabilizer G y)] [Countable (stabilizer G y)]

omit [DiscreteTopology (stabilizer G y)] [Countable (stabilizer G y)]
  [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- Restrict a measurable section to the orbit. The values outside the orbit
do not enter the lift. -/
noncomputable def OrbitLift.ofSection [SigmaCompactSpace G] {σ : X → G}
    (hc : Continuous (fun g : G ↦ g • y)) (hσ : Measurable σ)
    (hs : ∀ x ∈ orbit G y, σ x • y = x) (hy : μ (orbit G y)ᶜ = 0) :
    OrbitLift G y μ where
  sectionOn := fun x ↦ σ x
  measurable_sectionOn := hσ.comp measurable_subtypeVal
  sectionOn_smul x := hs x x.property
  measurableSet_orbit := MulAction.measurableSet_orbit G y hc
  measure_compl_orbit := hy

section

omit [DiscreteTopology (stabilizer G y)] [Countable (stabilizer G y)]
  [BorelSpace G] [LocallyCompactSpace G] [T2Space G]

variable [SigmaCompactSpace G] {σ : X → G} (hc : Continuous (fun g : G ↦ g • y))
  (hσ : Measurable σ)
  (hs : ∀ x ∈ orbit G y, σ x • y = x) (hy : μ (orbit G y)ᶜ = 0)

omit [IsTopologicalGroup G] in
/-- The section of the lift agrees with the given section on the orbit. -/
@[simp] theorem OrbitLift.ofSection_sectionOn (x : orbit G y) :
    (OrbitLift.ofSection hc hσ hs hy).sectionOn x = σ x := by rfl

omit [IsTopologicalGroup G] in
/-- A point on the orbit keeps its given representative. -/
theorem OrbitLift.ofSection_repr_of_mem {x : X} (hx : x ∈ orbit G y) :
    (OrbitLift.ofSection hc hσ hs hy).repr x = σ x := by
  simp [hx]

end

omit [Countable (stabilizer G y)] [T2Space G] [T2Space X] [OpensMeasurableSpace X] in
/-- Let `G` be locally compact. If the orbit map at `y` is continuous and the stabilizer
of `y` is discrete, the lift of a measure finite on compact sets is locally finite. -/
theorem OrbitLift.isLocallyFiniteMeasure_measure [IsFiniteMeasureOnCompacts μ]
    (hc : Continuous (fun g : G ↦ g • y)) :
    IsLocallyFiniteMeasure a.measure := by
  constructor
  intro g
  obtain ⟨V, hv, hgv, hi⟩ := TauCeti.isLocallyInjective_smul_const (H := G) (y := y) g
  obtain ⟨K, hK, hg, hk⟩ := exists_compact_subset hv hgv
  refine ⟨interior K, isOpen_interior.mem_nhds hg, ?_⟩
  refine lt_of_le_of_lt (a.measure_le_of_injOn isOpen_interior.measurableSet
    (hi.mono (interior_subset.trans hk))) ?_
  exact lt_of_le_of_lt (measure_mono (image_mono interior_subset)) (hK.image hc).measure_lt_top

end MulAction
