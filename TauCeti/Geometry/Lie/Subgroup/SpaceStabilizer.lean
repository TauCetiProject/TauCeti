/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Group.Units.Conjugation
import TauCeti.Geometry.Lie.Adjoint.InvariantSubmodule

/-!
# Stabilizers of subspaces under conjugation

A unit stabilizes a subspace if both the unit and its inverse preserve the subspace
by conjugation. In a finite-dimensional real normed algebra, the Lie algebra of this
group consists of the vectors whose commutators preserve the subspace.

## References

The Lie algebra test identifies directions that preserve the subspace in the opposite leaf
argument of G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Set Subgroup

namespace Submodule

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- In a complete algebra the commutator criterion holds for each closed subspace. -/
theorem mem_linearLieAlgebra_spaceStabilizer_iff [CompleteSpace E]
    {D : Submodule ℝ E} (hD : IsClosed (D : Set E)) {x : E} :
    x ∈ D.spaceStabilizer.linearLieAlgebra ↔ ∀ y ∈ D, x * y - y * x ∈ D := by
  rw [mem_linearLieAlgebra_iff,
    ← TauCeti.Lie.forall_exp_smul_mul_mem_iff_forall_commutator_mem x hD]
  have he (t : ℝ) (y : E) :
      Units.conjLinear ℝ (TauCeti.expUnit (t • x)) y =
        NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)) := by
    rw [Units.conjLinear_apply, Units.inv_eq_val_inv, TauCeti.expUnit_conj_eq]
  constructor
  · intro h t y hy
    rw [← he]
    exact (mem_spaceStabilizer_iff.mp (h t)).1 y hy
  · intro h t
    apply mem_spaceStabilizer_iff.mpr
    refine ⟨fun y hy ↦ by rw [he]; exact h t y hy, ?_⟩
    intro y hy
    rw [← TauCeti.expUnit_neg, ← neg_smul, he]
    exact h (-t) y hy

/-- In finite dimension the commutator criterion characterizes the Lie subalgebra. -/
@[simp] theorem mem_linearLieSubalgebra_spaceStabilizer_iff [FiniteDimensional ℝ E]
    {D : Submodule ℝ E} {x : E} :
    x ∈ D.spaceStabilizer.linearLieSubalgebra ↔ ∀ y ∈ D, x * y - y * x ∈ D := by
  have := FiniteDimensional.completeSpace ℝ E
  have hD : IsClosed (D : Set E) := D.isClosed_of_finiteDimensional
  rw [mem_linearLieSubalgebra_iff (isClosed_spaceStabilizer hD),
    mem_linearLieAlgebra_spaceStabilizer_iff hD]

end Submodule
