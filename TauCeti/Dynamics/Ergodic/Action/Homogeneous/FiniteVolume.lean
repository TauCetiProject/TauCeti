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
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Group.Action
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Dynamics.Ergodic.Action.Map

/-!
# Translation of closed orbits of finite volume

`Subgroup.HasFiniteVolumeOrbit` records that an orbit is closed and carries an
invariant probability. Ratner's orbit closure and equidistribution theorems
use these orbits. `Subgroup.HasFiniteVolumeOrbit.map_conj` changes the base
point and conjugates the acting subgroup. This lets us compare orbits through
a common point.

## References

* Dave Witte Morris, *Introduction to Arithmetic Groups* (2015, version 6),
  Theorem 20.1.3 and Remarks 20.1.4–20.1.5, pp. 406–407, for the condition
  that the orbit be closed and have finite volume.
-/

public section

open MeasureTheory Set MulAction
open scoped Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {x : X}
  [MeasurableSpace X] {μ : Measure X}

private theorem conjAct_smul_eq_map (g : G) (H : Subgroup G) :
    ConjAct.toConjAct g • H = H.map (MulAut.conj g).toMonoidHom := by
  -- The endomorphism associated to the conjugation action of `g` is `MulAut.conj g`.
  rw [Subgroup.pointwise_smul_def]
  rfl

/-- The translated measure gives the complement of the conjugate orbit the same mass
as the original measure gives the complement of the original orbit. -/
theorem measure_map_smul_compl_orbit_map_conj [MeasurableConstSMul G X] (g : G) :
    μ.map (g • ·) (orbit (H.map (MulAut.conj g).toMonoidHom) (g • x))ᶜ = μ (orbit H x)ᶜ := by
  rw [TauCeti.MulAction.orbit_smul_of_conjAct_smul_eq (conjAct_smul_eq_map g H),
    ← Set.smul_set_compl, (measurableEmbedding_const_smul g).map_apply,
    Set.preimage_smul, inv_smul_smul]

variable [TopologicalSpace X]

/-- The orbit is closed and carries an invariant probability. -/
structure HasFiniteVolumeOrbit (H : Subgroup G) (x : X) : Prop where
  isClosed_orbit : IsClosed (orbit H x)
  exists_isProbabilityMeasure : ∃ σ : Measure X, IsProbabilityMeasure σ ∧ σ (orbit H x)ᶜ = 0 ∧
    ∀ l : H, MeasurePreserving (fun y : X ↦ l • y) σ σ

/-- If `H` has a closed orbit of finite volume through `x`, its conjugate by `g` has
a closed orbit of finite volume through `g • x`. -/
theorem HasFiniteVolumeOrbit.map_conj [ContinuousConstSMul G X] [MeasurableConstSMul G X]
    (hv : HasFiniteVolumeOrbit H x) (g : G) :
    HasFiniteVolumeOrbit (H.map (MulAut.conj g).toMonoidHom) (g • x) := by
  obtain ⟨μ, hμ, ho, hi⟩ := hv.exists_isProbabilityMeasure
  have := SMulInvariantMeasure.of_measurePreserving hi
  have := smulInvariantMeasure_map_conj (H := H) (μ := μ) g
  refine ⟨?_, μ.map (g • ·),
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr hμ,
    (measure_map_smul_compl_orbit_map_conj g).trans ho, fun l ↦ measurePreserving_smul l _⟩
  rw [TauCeti.MulAction.orbit_smul_of_conjAct_smul_eq (conjAct_smul_eq_map g H)]
  exact hv.isClosed_orbit.smul g

end Subgroup
