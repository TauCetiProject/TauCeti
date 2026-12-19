/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.Lindelof
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic

/-!
# The stable component group of a separable Banach algebra is countable

Let `R` be a real Banach algebra. The identity component of `GLₙ(R)` is open, since `GLₙ(R)` is
locally path connected, so the class map `GLₙ(R) → GL_∞(R) / GL_∞(R)₀` to the stable component
group is locally constant (`TauCeti.StableComponentGroup.isLocallyConstant_mk`). If `R` is
separable, then so is `GLₙ(R)`, the map has countable range, and every class comes from some
`GLₙ(R)`. Hence the stable component group of `R` is countable
(`TauCeti.StableComponentGroup.instCountableOfSeparableSpace`).

## Main declarations

* `TauCeti.StableComponentGroup.isLocallyConstant_mk`: the class map from `GLₙ(R)` is locally
  constant.
* `TauCeti.StableComponentGroup.instCountableOfSeparableSpace`: the stable component group of a
  separable Banach algebra is countable.
-/

public section

open Matrix TopologicalSpace

namespace TauCeti.StableComponentGroup

variable {R : Type*} [NormedRing R] [NormedSpace ℝ R] [CompleteSpace R]

/-- The class map `GLₙ(R) → GL_∞(R) / GL_∞(R)₀` is locally constant, since the identity component
of `GLₙ(R)` is open. -/
theorem isLocallyConstant_mk (n : ℕ) : IsLocallyConstant (mk R n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun v ↦ ?_
  have hopen : IsOpen (connectedComponent (1 : GL (Fin n) R)) := isOpen_connectedComponent
  have hc : Continuous fun w : GL (Fin n) R ↦ v⁻¹ * w := continuous_const.mul continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds (by simpa using mem_connectedComponent))] with w hw
  exact (mk_eq_mk_iff.2 ⟨n, le_rfl, by simpa using hw⟩).symm

variable [SeparableSpace R]

/-- **The stable component group of a separable Banach algebra is countable.** -/
instance instCountableOfSeparableSpace : Countable (StableComponentGroup R) := by
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n ↦
    (isLocallyConstant_mk (R := R) n).range_countable).mono ?_)
  intro x _
  obtain ⟨n, u, rfl⟩ := exists_mk x
  exact Set.mem_iUnion.2 ⟨n, u, rfl⟩

end TauCeti.StableComponentGroup
