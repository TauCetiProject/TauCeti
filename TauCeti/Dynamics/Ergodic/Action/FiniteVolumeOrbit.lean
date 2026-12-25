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
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Dynamics.Ergodic.Action.Map

/-!
# Translation of closed orbits of finite volume

Let a subgroup `H` act on a point `x`. Translation by `g` takes the orbit to the
orbit of `g • x` under the conjugate of `H`. It takes an invariant probability on the
first orbit to an invariant probability on the second.
-/

public section

open MeasureTheory Set MulAction
open scoped Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {x : X}

variable [MeasurableSpace X] {μ : Measure X}

/-- The conjugate subgroup preserves the translated measure. -/
theorem smulInvariantMeasure_map_conj [MeasurableConstSMul G X] (g : G)
    [SMulInvariantMeasure H X μ] :
    SMulInvariantMeasure (H.map (MulAut.conj g).toMonoidHom) X (μ.map (g • ·)) := by
  refine ((measurableEmbedding_const_smul g).smulInvariantMeasure_map_iff_of_surjective
    ((MulAut.conj g).toMonoidHom.subgroupMap_surjective H) ?_).mpr inferInstance
  intro a y
  change g • (a.val • y) = (g * a.val * g⁻¹) • (g • y)
  rw [mul_smul, inv_smul_smul, mul_smul]

/-- Translation preserves the condition that the complement of an orbit has measure zero. -/
theorem map_smul_orbit_compl [MeasurableConstSMul G X] (g : G) (hμ : μ (orbit H x)ᶜ = 0) :
    μ.map (g • ·) (orbit (H.map (MulAut.conj g).toMonoidHom) (g • x))ᶜ = 0 := by
  rw [TauCeti.MulAction.orbit_smul_of_conjAct_smul_eq (H := H)
      (show ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom from rfl),
    ← Set.smul_set_compl]
  refine ((MeasurableEquiv.smul g).map_apply _).trans ?_
  refine (congrArg μ ?_).trans hμ
  ext y
  simp only [mem_preimage, MeasurableEquiv.smul_apply, smul_mem_smul_set_iff]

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
  · rw [TauCeti.MulAction.orbit_smul_of_conjAct_smul_eq (H := H)
      (show ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom from rfl)]
    exact hv.orbit_closed.smul g

end Subgroup
