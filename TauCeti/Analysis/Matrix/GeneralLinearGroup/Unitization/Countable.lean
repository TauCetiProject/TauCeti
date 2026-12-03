/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.Lindelof
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
public import TauCeti.Analysis.Normed.Algebra.Unitization.Separable

/-!
# `K₁` of a separable C⋆-algebra is countable

Let `R` be a separable real Banach algebra. The identity component of `GLₙ(R)` is open, since
`GLₙ(R)` is locally path connected, so the class map `GLₙ(R) → GL_∞(R) / GL_∞(R)₀` to the stable
component group is locally constant. As `GLₙ(R)` is separable, the map has countable range, and
every class comes from some `GLₙ(R)`. Hence the stable component group of `R` is countable
(`TauCeti.StableComponentGroup.instCountableOfSeparableSpace`), and so is the `K₁`-group
`TauCeti.UnitizationKOne ℂ A` of a separable C⋆-algebra `A`, a subgroup of the stable component
group of the unitization.

This is the countability of `K`-groups of separable C⋆-algebras in OperatorKTheory K2.3.

## Main declarations

* `TauCeti.StableComponentGroup.instCountableOfSeparableSpace`: the stable component group of a
  separable Banach algebra is countable.
* `TauCeti.UnitizationKOne.instCountableOfSeparableSpace`: `K₁(A)` is countable for separable `A`.
-/

public section

open Matrix TopologicalSpace

namespace TauCeti

namespace StableComponentGroup

variable {R : Type*} [NormedRing R] [NormedSpace ℝ R] [CompleteSpace R]

/-- The class map `GLₙ(R) → GL_∞(R) / GL_∞(R)₀` is locally constant, since the identity component
of `GLₙ(R)` is open. -/
private theorem isLocallyConstant_mk (n : ℕ) : IsLocallyConstant (mk R n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun v ↦ ?_
  have hopen : IsOpen (connectedComponent (1 : GL (Fin n) R)) := isOpen_connectedComponent
  have hc : Continuous fun w : GL (Fin n) R ↦ v⁻¹ * w := continuous_const.mul continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds (by simpa using mem_connectedComponent))] with w hw
  exact (mk_eq_mk_iff.2 ⟨n, le_rfl, by simpa using hw⟩).symm

variable [SeparableSpace R]

/-- **The stable component group of a separable Banach algebra is countable.** -/
instance instCountableOfSeparableSpace : Countable (StableComponentGroup R) := by
  have (n : ℕ) : SecondCountableTopology (GL (Fin n) R) := by
    have : SecondCountableTopology (Matrix (Fin n) (Fin n) R) :=
      inferInstanceAs (SecondCountableTopology (Fin n → Fin n → R))
    have : SecondCountableTopology (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.secondCountableTopology
    exact Units.isEmbedding_embedProduct (M := Matrix (Fin n) (Fin n) R)
      |>.isInducing.secondCountableTopology
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n ↦
    (isLocallyConstant_mk (R := R) n).range_countable).mono ?_)
  intro x _
  obtain ⟨n, u, rfl⟩ := exists_mk x
  exact Set.mem_iUnion.2 ⟨n, u, rfl⟩

end StableComponentGroup

namespace UnitizationKOne

variable {A : Type*} [NonUnitalCStarAlgebra A] [SeparableSpace A]

/-- **`K₁` of a separable C⋆-algebra is countable.** -/
instance instCountableOfSeparableSpace : Countable (UnitizationKOne ℂ A) :=
  inferInstance

end UnitizationKOne

end TauCeti
