/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Units
public import TauCeti.Topology.Algebra.Module.PositiveEigenbasis
public import TauCeti.Geometry.Lie.Subgroup.Contracting
import TauCeti.Analysis.Calculus.FDeriv.Submodule

/-!
# Lie algebras of contraction groups of units

For a unit `s` of a finite-dimensional real normed algebra, the Lie algebra
of the contraction group consists of the vectors whose iterates under
conjugation by `s` tend to zero. The proof differentiates an exponential
line in the closed subspace of contracting displacements.

Suppose conjugation by `s` has a basis of eigenvectors with positive eigenvalues.
The Lie algebra of the contraction group of conjugation by `s⁻¹` is then the sum
of the eigenspaces of conjugation by `s` with eigenvalues greater than one.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.5.
-/

public section

open Module.End (PositiveEigenbasis)
open ContinuousMulEquiv (contractingSubgroup)
open Filter NormedSpace TauCeti TauCeti.ContinuousAut
open scoped Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E] {s : Eˣ}

namespace Subgroup

attribute [local instance] finiteDimensionalCompleteSpaceLinearLieAlgebra

/-- The Lie algebra of the contraction group consists of the vectors whose iterates
under conjugation by `s` tend to zero. -/
@[simp] theorem mem_linearLieSubalgebra_contractingSubgroup_iff {x : E} :
    x ∈ (contractingSubgroup (conj s)).linearLieSubalgebra ↔
      Tendsto (fun n ↦ (Units.conjLinear ℝ s)^[n] x) atTop (𝓝 0) := by
  let D := (Units.conjLinear ℝ s).contractingSubmodule
  rw [mem_linearLieSubalgebra_iff_forall_expUnit_smul_mem, ← Module.End.mem_contractingSubmodule]
  constructor
  · intro h
    have hd : HasDerivAt (fun t : ℝ ↦ exp (t • x)) x 0 := by
      simpa using hasDerivAt_exp_smul_const x (0 : ℝ)
    have hm (t : ℝ) : exp (t • x) - exp ((0 : ℝ) • x) ∈ D := by
      simpa only [zero_smul, exp_zero, expUnit_coe] using
        (mem_contractingSubgroup_conj_iff (𝕜 := ℝ)).mp (h t)
    simpa [D] using hd.hasFDerivAt.apply_mem_of_eventually_sub_mem D.isClosed_of_finiteDimensional
      (.of_forall hm) 1
  · intro hx t
    exact expUnit_mem_contractingSubgroup (Module.End.mem_contractingSubmodule.mp (D.smul_mem t hx))

end Subgroup

namespace Module.End.PositiveEigenbasis

variable {ι : Type*} (C : PositiveEigenbasis (Units.conjLinear ℝ s) ι)

include C in
/-- Suppose conjugation by `s` has a positive eigenbasis. A vector belongs to the Lie
algebra of the contraction group of conjugation by `s⁻¹` if and only if it belongs to
the sum of the eigenspaces of conjugation by `s` with eigenvalues greater than one. -/
theorem mem_linearLieSubalgebra_contractingSubgroup_inv_iff {x : E} :
    x ∈ (contractingSubgroup (conj s⁻¹)).linearLieSubalgebra ↔
      x ∈ (Units.conjLinear ℝ s).eigenPart ⊤ (1 < ·) := by
  have : Finite ι := Module.Finite.finite_basis C.b
  have hi : Units.conjLinear ℝ s * Units.conjLinear ℝ s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [Subgroup.mem_linearLieSubalgebra_contractingSubgroup_iff,
    C.tendsto_iterate_nhds_zero_iff_of_mul_eq_one hi,
    C.b.mem_eigenPart_iff C.apply_basis]
  simp

end Module.End.PositiveEigenbasis
