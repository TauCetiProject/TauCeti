/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Translation of closed orbits of finite volume

Let a subgroup `H` act on a point `x`. Translation by `g` takes the orbit to the
orbit of `g • x` under the conjugate of `H`. It takes an invariant probability on the
first orbit to an invariant probability on the second.
-/

public section

open MeasureTheory Set MulAction

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {x : X}

/-- Conjugating the acting subgroup and translating the base point translate the orbit. -/
theorem orbit_map_conj (g : G) (H : Subgroup G) (x : X) :
    orbit (H.map (MulAut.conj g).toMonoidHom) (g • x) = (g⁻¹ • ·) ⁻¹' orbit H x := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb, he⟩ := a.property
    refine ⟨⟨b, hb⟩, ?_⟩
    change b • x = g⁻¹ • a.val • g • x
    change g * b * g⁻¹ = a.val at he
    rw [← he, mul_smul, inv_smul_smul, mul_smul, inv_smul_smul]
  rintro ⟨a, ha⟩
  refine ⟨⟨_, a.val, a.property, rfl⟩, ?_⟩
  change a.val • x = g⁻¹ • y at ha
  change (g * a.val * g⁻¹) • (g • x) = y
  rw [mul_smul, inv_smul_smul, mul_smul, ha, smul_inv_smul]

variable [MeasurableSpace X] {μ : Measure X}

/-- The conjugate subgroup preserves the translated measure. -/
theorem smulInvariantMeasure_map_conj [MeasurableConstSMul G X] (g : G)
    [SMulInvariantMeasure H X μ] :
    SMulInvariantMeasure (H.map (MulAut.conj g).toMonoidHom) X (μ.map (g • ·)) := by
  constructor
  intro k S hS
  obtain ⟨a, ha, he⟩ := k.property
  change g * a * g⁻¹ = k.val at he
  have he' : (g • ·) ⁻¹' ((k • ·) ⁻¹' S) = (a • ·) ⁻¹' ((g • ·) ⁻¹' S) := by
    ext y
    change k.val • (g • y) ∈ S ↔ g • (a • y) ∈ S
    rw [← he, mul_smul, inv_smul_smul, mul_smul]
  rw [Measure.map_apply (measurable_const_smul g) (hS.preimage (measurable_const_smul k)),
    Measure.map_apply (measurable_const_smul g) hS, he']
  exact (measurePreserving_smul (⟨a, ha⟩ : H) μ).measure_preimage
    (hS.preimage (measurable_const_smul g)).nullMeasurableSet

/-- Translation preserves the condition that the complement of an orbit has measure zero. -/
theorem map_smul_orbit_compl [MeasurableConstSMul G X] (g : G) (hμ : μ (orbit H x)ᶜ = 0) :
    μ.map (g • ·) (orbit (H.map (MulAut.conj g).toMonoidHom) (g • x))ᶜ = 0 := by
  rw [orbit_map_conj]
  refine ((MeasurableEquiv.smul g).map_apply _).trans ?_
  refine (congrArg μ ?_).trans hμ
  ext y
  simp only [mem_preimage, mem_compl_iff, MeasurableEquiv.smul_apply, inv_smul_smul]

variable [TopologicalSpace G] [TopologicalSpace X]

/-- A closed orbit of a connected closed subgroup carrying an
invariant probability. -/
structure HasFiniteVolumeOrbit (H : Subgroup G) (x : X) : Prop where
  closed : IsClosed (H : Set G)
  connected : ConnectedSpace H
  orbit_closed : IsClosed (orbit H x)
  probability : ∃ σ : Measure X, IsProbabilityMeasure σ ∧ SMulInvariantMeasure H X σ ∧
    σ (orbit H x)ᶜ = 0

/-- Translating a closed orbit of finite volume conjugates its subgroup. -/
theorem HasFiniteVolumeOrbit.conjugate [SeparatelyContinuousMul G]
    [ContinuousConstSMul G X] [MeasurableConstSMul G X]
    (hv : HasFiniteVolumeOrbit H x) (g : G) :
    HasFiniteVolumeOrbit (H.map (MulAut.conj g).toMonoidHom) (g • x) := by
  obtain ⟨μ, hμ, hi, ho⟩ := hv.probability
  refine ⟨isClosed_map_conj hv.closed g, ?_, ?_, μ.map (g • ·),
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr hμ,
    smulInvariantMeasure_map_conj _, map_smul_orbit_compl g ho⟩
  · have hc : IsConnected (H : Set G) := isConnected_iff_connectedSpace.mpr hv.connected
    exact isConnected_iff_connectedSpace.mp
      ⟨⟨1, one_mem _⟩, isPreconnected_map_conj hc.isPreconnected g⟩
  · rw [orbit_map_conj]
    exact hv.orbit_closed.preimage (continuous_const_smul _)

end Subgroup
