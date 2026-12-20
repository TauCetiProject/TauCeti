/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Topology.Algebra.Group.Units.Conjugation
import TauCeti.Geometry.Lie.Adjoint.InvariantSubmodule
import TauCeti.Geometry.Lie.Exponential.Units.Basic

/-!
# Stabilizers of subspaces under conjugation

A unit stabilizes a subspace if both the unit and its inverse preserve the subspace
by conjugation. Over the reals, the Lie algebra of this group consists of the vectors
whose commutators preserve the subspace.
-/

@[expose] public section

open Set

namespace Subgroup

section

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- The subgroup of units whose conjugation action preserves `D`. -/
def spaceStabilizer (D : Submodule R E) : Subgroup Eˣ where
  carrier := {g | (∀ y ∈ D, Units.conjLinear R g y ∈ D) ∧
    (∀ y ∈ D, Units.conjLinear R g⁻¹ y ∈ D)}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    rw [Set.mem_ofPred, map_mul, mul_inv_rev, map_mul]
    exact ⟨fun y hy ↦ hg _ (hh y hy), fun y hy ↦ hh' _ (hg' y hy)⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    rw [Set.mem_ofPred, inv_inv]
    exact ⟨hg', hg⟩

/-- The stabilizer of a closed submodule is closed. -/
theorem isClosed_spaceStabilizer [TopologicalSpace E] [ContinuousMul E]
    {D : Submodule R E} (hD : IsClosed (D : Set E)) :
    IsClosed (spaceStabilizer D : Set Eˣ) := by
  have h : IsClosed {g : Eˣ | ∀ y ∈ D, Units.conjLinear R g y ∈ D} := by
    rw [show {g : Eˣ | ∀ y ∈ D, Units.conjLinear R g y ∈ D} =
        ⋂ y ∈ D, {g : Eˣ | Units.conjLinear R g y ∈ D} by ext; simp]
    exact isClosed_biInter fun y _ ↦ hD.preimage
      (continuous_id.conjLinear_apply R (continuous_const (y := y)))
  exact h.inter (h.preimage continuous_inv)

end

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]

/-- The Lie algebra of a subspace stabilizer consists of the elements whose commutators
with all vectors of the subspace belong to that subspace. -/
theorem mem_lie_spaceStabilizer {D : Submodule ℝ E} {x : E} :
    x ∈ (spaceStabilizer D).linearLieSubalgebra ↔ ∀ y ∈ D, x * y - y * x ∈ D := by
  have := FiniteDimensional.completeSpace ℝ E
  have hD : IsClosed (D : Set E) := D.isClosed_of_finiteDimensional
  rw [mem_linearLieSubalgebra_iff (isClosed_spaceStabilizer hD), mem_linearLieAlgebra_iff,
    ← TauCeti.Lie.forall_exp_smul_mul_mem_iff_forall_commutator_mem x hD]
  have he (t : ℝ) (y : E) :
      Units.conjLinear ℝ (TauCeti.expUnit (t • x)) y =
        NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)) := by
    rw [Units.conjLinear_apply, Units.inv_eq_val_inv, TauCeti.expUnit_conj_eq]
  constructor
  · intro h t y hy
    rw [← he]
    exact (h t).1 y hy
  · intro h t
    refine ⟨fun y hy ↦ by rw [he]; exact h t y hy, ?_⟩
    intro y hy
    rw [← TauCeti.expUnit_neg, ← neg_smul, he]
    exact h (-t) y hy

end Subgroup
