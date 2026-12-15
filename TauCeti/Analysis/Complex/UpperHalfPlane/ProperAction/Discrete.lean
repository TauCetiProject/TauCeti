/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Proper discontinuity of discrete projective subgroups

A discrete subgroup of the full projective isometry group `PGL(2, ℝ)` acts properly
discontinuously on the upper half-plane. Its positive-determinant part has index at
most two and pulls back to a discrete subgroup of `PSL(2, ℝ)`. Proper discontinuity
passes to its image under the equivariant projective inclusion and then to the
finite-index overgroup. Orientation-reversing elements are included.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

/-- A discrete subgroup of the full projective isometry group acts properly
discontinuously on the upper half-plane. -/
instance properlyDiscontinuousSMul_upperHalfPlane (Γ : Subgroup PGL(2, ℝ))
    [DiscreteTopology Γ] : ProperlyDiscontinuousSMul Γ ℍ := by
  let f := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)
  have hd : DiscreteTopology (Γ.comap f) :=
    DiscreteTopology.preimage_of_continuous_injective (Γ : Set PGL(2, ℝ))
      Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL
      Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have : ProperlyDiscontinuousSMul (Γ.comap f) ℍ :=
    ((Γ.comap f).properlyDiscontinuousSMul_iff_discreteTopology).mpr hd
  have hmap : ProperlyDiscontinuousSMul ((Γ.comap f).map f) ℍ :=
    (f.subgroupMap_surjective (Γ.comap f)).properlyDiscontinuousSMul
      fun g z ↦ UpperHalfPlane.toPGL_smul g.val z
  have : ProperlyDiscontinuousSMul ↥(f.range ⊓ Γ : Subgroup PGL(2, ℝ)) ℍ := by
    rw [← Subgroup.map_comap_eq]
    exact hmap
  have hindex : f.range.IsFiniteRelIndex Γ :=
    Matrix.ProjectiveSpecialLinearGroup.isFiniteRelIndex_range_toPGL Γ
  have : (f.range ⊓ Γ).IsFiniteRelIndex Γ :=
    Subgroup.IsFiniteRelIndex.inf hindex inferInstance
  exact ProperlyDiscontinuousSMul.ofFiniteRelIndex Γ (f.range ⊓ Γ)

end Subgroup
