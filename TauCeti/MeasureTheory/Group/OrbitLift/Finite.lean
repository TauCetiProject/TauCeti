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
Sigma compactness of the group gives measurability of the orbit.

For a discrete stabilizer and a measure finite on compact sets,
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
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} (a : OrbitLift G y μ)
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
    have hc : Continuous (fun g : G ↦ g • y) := continuous_id.smul continuous_const
    simpa only [orbit] using (isSigmaCompact_range hc).measurableSet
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
  simp [hx]

end

omit [Countable (stabilizer G y)] [T2Space G] [T2Space X] [OpensMeasurableSpace X] in
/-- A lift through a discrete stabilizer is locally finite if the base measure
is finite on compact sets. -/
theorem OrbitLift.isLocallyFiniteMeasure_measure [IsFiniteMeasureOnCompacts μ] :
    IsLocallyFiniteMeasure a.measure := by
  constructor
  intro g
  obtain ⟨V, hv, hgv, hi⟩ := TauCeti.isLocallyInjective_smul_const (H := G) (y := y) g
  obtain ⟨K, hK, hg, hk⟩ := exists_compact_subset hv hgv
  have hc : Continuous (fun g : G ↦ g • y) := continuous_id.smul continuous_const
  let B (s : stabilizer G y) := (fun x ↦ a.repr x * s.val) ⁻¹' interior K
  have hm (s : stabilizer G y) : MeasurableSet (B s) :=
    (a.measurable_repr.mul_const _) isOpen_interior.measurableSet
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro s t hst
    refine disjoint_left.mpr fun x hs ht ↦ hst (Subtype.ext (mul_left_cancel (a := a.repr x) ?_))
    apply hi (hk (interior_subset hs)) (hk (interior_subset ht))
    simp only [mul_smul, mem_stabilizer_iff.mp s.property, mem_stabilizer_iff.mp t.property]
  refine ⟨interior K, isOpen_interior.mem_nhds hg, ?_⟩
  rw [a.measure_def, Measure.sum_apply _ isOpen_interior.measurableSet]
  simp_rw [Measure.map_apply (a.measurable_repr.mul_const _) isOpen_interior.measurableSet]
  refine lt_of_le_of_lt ?_ ((hK.image hc).measure_lt_top (μ := μ))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun I ↦ ?_
  rw [← measure_biUnion_finset (hd.set_pairwise I) (fun i _ ↦ hm i)]
  apply measure_mono_ae
  filter_upwards [a.ae_mem_orbit] with x hx h
  obtain ⟨s, _, hs⟩ := mem_iUnion₂.mp h
  refine ⟨a.repr x * s.val, interior_subset hs, ?_⟩
  simp only [mul_smul, mem_stabilizer_iff.mp s.property, a.repr_smul x hx]

end MulAction
