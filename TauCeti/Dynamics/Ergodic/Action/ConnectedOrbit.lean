/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# An ergodic measure on a single component orbit

Assume that the identity component of a closed subgroup has countable index.
A connected acting group preserves each orbit of that component. Ergodicity
therefore selects one such orbit of full measure.
-/

public section

open Filter Set MeasureTheory MulAction Topology

namespace MulAction

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] {U H : Subgroup G}

/-- Choose one point from each component of the group. Their component
orbits cover the original orbit. -/
theorem orbit_eq_iUnion_component_orbits (H : Subgroup G) (y : X) :
    ∃ x : H ⧸ Subgroup.connectedComponentOfOne H → X,
      (∀ c, x c ∈ orbit H y) ∧
      orbit H y = ⋃ c, orbit H.ambientConnectedComponentOfOne (x c) := by
  let N := Subgroup.connectedComponentOfOne H
  obtain ⟨r, hr⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
  refine ⟨fun c ↦ (r c).val • y, fun c ↦ ⟨r c, rfl⟩, ?_⟩
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    let c := QuotientGroup.mk' N h
    have hn : h / r c ∈ N := QuotientGroup.eq_iff_div_mem.mp (hr c).symm
    have ha : (↑(h / r c) : G) ∈ H.ambientConnectedComponentOfOne :=
      Subgroup.mem_ambientConnectedComponentOfOne.mpr ⟨h / r c, hn, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨c, ⟨_, ha⟩, ?_⟩
    change (h / r c) • r c • y = h • y
    rw [← mul_smul, div_mul_cancel]
  · intro hz
    obtain ⟨c, l, rfl⟩ := mem_iUnion.mp hz
    let b : H := ⟨l.val, H.ambientConnectedComponentOfOne_le l.property⟩
    exact ⟨b * r c, mul_smul b (r c) y⟩

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ContinuousSMul G X] {ν : Measure X}

omit [IsTopologicalGroup G] in
/-- The orbit of a closed subgroup of a sigma-compact group is Borel. -/
theorem measurableSet_orbit_of_isClosed [SigmaCompactSpace G]
    (hH : IsClosed (H : Set G)) (y : X) : MeasurableSet (orbit H y) := by
  have : SigmaCompactSpace H := hH.sigmaCompactSpace
  have hc : Continuous (fun h : H ↦ h • y) :=
    continuous_subtypeVal.smul continuous_const
  exact (isSigmaCompact_range hc).measurableSet

omit [IsTopologicalGroup G] in
/-- A positive-measure orbit of a closed group containing the acting group
has full measure. -/
theorem measure_compl_orbit_eq_zero [SigmaCompactSpace G] [ErgodicSMul U X ν]
    (hH : IsClosed (H : Set G)) (hUH : U ≤ H) {y : X}
    (hy : ν (orbit H y) ≠ 0) : ν (orbit H y)ᶜ = 0 := by
  have hi (u : U) : (fun z ↦ u • z) ⁻¹' orbit H y =ᵐ[ν] orbit H y := by
    let h := Subgroup.inclusion hUH u
    change (fun z ↦ h • z) ⁻¹' orbit H y =ᵐ[ν] orbit H y
    rw [Set.preimage_smul, MulAction.smul_orbit]
  have he := aeconst_of_forall_preimage_smul_ae_eq U
    (measurableSet_orbit_of_isClosed hH y).nullMeasurableSet hi
  exact (eventuallyEmptyOrUniv_iff.mp he).resolve_right
    (fun h ↦ hy (measure_eq_zero_iff_ae_notMem.mpr h))

variable [SigmaCompactSpace G] [Countable (H ⧸ Subgroup.connectedComponentOfOne H)]
  [ConnectedSpace U] [ErgodicSMul U X ν]

/-- Even positive mass on one orbit suffices. Some orbit of the identity
component of the subgroup then has full measure. -/
theorem exists_component_orbit_of_positive
    (hH : IsClosed (H : Set G)) (hUH : U ≤ H) {y : X} (hy : ν (orbit H y) ≠ 0) :
    ∃ x ∈ orbit H y, ν (orbit H.ambientConnectedComponentOfOne x)ᶜ = 0 := by
  obtain ⟨x, hx, he⟩ := orbit_eq_iUnion_component_orbits H y
  rw [he] at hy
  obtain ⟨c, hc⟩ : ∃ c, ν (orbit H.ambientConnectedComponentOfOne (x c)) ≠ 0 := by
    by_contra! h
    exact hy (measure_iUnion_null h)
  exact ⟨x c, hx c, measure_compl_orbit_eq_zero
    (Subgroup.isClosed_ambientConnectedComponentOfOne hH)
    (Subgroup.le_ambientConnectedComponentOfOne hUH) hc⟩

/-- A single orbit of a closed subgroup that carries the ergodic measure
can be reduced to an orbit of a closed connected subgroup. -/
theorem exists_connected_subgroup_orbit_of_closed
    (hH : IsClosed (H : Set G)) (hUH : U ≤ H)
    (y : X) (hy : ν (orbit H y)ᶜ = 0) :
    ∃ (L : Subgroup G) (x : X), U ≤ L ∧ L ≤ H ∧ IsClosed (L : Set G) ∧
      ConnectedSpace L ∧ x ∈ orbit H y ∧ ν (orbit L x)ᶜ = 0 := by
  suffices ∃ x ∈ orbit H y, ν (orbit H.ambientConnectedComponentOfOne x)ᶜ = 0 by
    obtain ⟨x, hx, hx'⟩ := this
    exact ⟨H.ambientConnectedComponentOfOne, x, Subgroup.le_ambientConnectedComponentOfOne hUH,
      H.ambientConnectedComponentOfOne_le, Subgroup.isClosed_ambientConnectedComponentOfOne hH,
      inferInstance, hx, hx'⟩
  by_cases hν : ν = 0
  · exact ⟨y, mem_orbit_self y, by simp [hν]⟩
  have : NeZero ν := ⟨hν⟩
  apply exists_component_orbit_of_positive hH hUH
  exact frequently_ae_iff.mp (show ∀ᵐ z ∂ν, z ∈ orbit H y from hy).frequently

end MulAction
