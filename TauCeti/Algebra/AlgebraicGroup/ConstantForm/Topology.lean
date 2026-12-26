/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.Topology.Algebra.Algebra.FixedInvertedUnits
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Algebra.GroupWithZero.Regular

/-!
# The topology of the matrix group preserving a constant form

For a square matrix `C` over a topological commutative ring `R`, the group
`TauCeti.ConstantForm.pointsSubgroup C` of invertible matrices `g` with `g C gᵀ = C` is a
topological group. If `det C` is nonzero and `R` is a `T₁` space without zero divisors, the
determinant takes only the values `1` and `-1` on this group, so it is constant on the identity
component.

Over `ℂ` and for invertible `C`, the group consists of the units inverted by an anti-endomorphism of
the matrix algebra. So every group between it and its identity component, such as the subgroup of
matrices of determinant one, is a group of fixed and inverted units up to components
(`Subgroup.IsFixedInvertedUnitsUpToComponent`).

## Main results

* `TauCeti.ConstantForm.ambientConnectedComponentOfOne_pointsSubgroup_le_ker_det`: the identity
  component of the group preserving `C` consists of matrices of determinant one.
* `TauCeti.ConstantForm.isFixedInvertedUnitsUpToComponent_pointsSubgroup`,
  `TauCeti.ConstantForm.isFixedInvertedUnitsUpToComponent_pointsSubgroup_inf_ker_det`: the
  isometry group of an invertible complex matrix, orthogonal or symplectic when the matrix is
  symmetric or alternating, and its subgroup of matrices of determinant one are groups of fixed and
  inverted units up to components.
-/

public section

open Matrix

namespace TauCeti.ConstantForm

/-- The identity component of the isometry group of a matrix with nonzero determinant consists of
matrices of determinant one. -/
theorem ambientConnectedComponentOfOne_pointsSubgroup_le_ker_det {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [NoZeroDivisors R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] {C : Matrix ι ι R} (hC : C.det ≠ 0) :
    (pointsSubgroup C).ambientConnectedComponentOfOne ≤
      (GeneralLinearGroup.det : GL ι R →* Rˣ).ker := by
  have hdet : Set.MapsTo (fun g : GL ι R ↦ (g : Matrix ι ι R).det)
      (pointsSubgroup C).ambientConnectedComponentOfOne {1, -1} :=
    fun g hg ↦ mul_self_eq_one_iff.mp <| (sq _).symm.trans <|
      det_sq_eq_one_of_mul_mul_transpose_eq (.of_ne_zero hC)
        ((mem_pointsSubgroup_iff g).mp (Subgroup.ambientConnectedComponentOfOne_le _ hg))
  intro g hg
  ext
  simpa using (Subgroup.isPreconnected_ambientConnectedComponentOfOne _).constant_of_mapsTo
    (Set.toFinite {1, -1}).isDiscrete (by fun_prop) hdet hg (one_mem _)

section FixedInvertedUnits

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A group of matrices lying between the isometry group of an invertible matrix `J` and its
identity component is a group of fixed and inverted units up to components. -/
theorem isFixedInvertedUnitsUpToComponent_of_le_pointsSubgroup {J : GL n ℂ} {H : Subgroup (GL n ℂ)}
    (hH : H ≤ pointsSubgroup (J : Matrix n n ℂ))
    (hH' : (pointsSubgroup (J : Matrix n n ℂ)).ambientConnectedComponentOfOne ≤ H) :
    H.IsFixedInvertedUnitsUpToComponent := by
  have hJ := fixedInvertedUnits_transposeConjAlgHom_eq_pointsSubgroup J
  exact Subgroup.isFixedInvertedUnitsUpToComponent_iff.mpr
    ⟨∅, {transposeConjAlgHom _ J⁻¹.isUnit}, by rwa [hJ], by rwa [hJ]⟩

/-- **Isometry groups.** The isometry group of an invertible matrix `J`, orthogonal or symplectic
when `J` is symmetric or alternating, is a group of fixed and inverted units up to components. -/
theorem isFixedInvertedUnitsUpToComponent_pointsSubgroup (J : GL n ℂ) :
    (pointsSubgroup (J : Matrix n n ℂ)).IsFixedInvertedUnitsUpToComponent :=
  isFixedInvertedUnitsUpToComponent_of_le_pointsSubgroup le_rfl
    (Subgroup.ambientConnectedComponentOfOne_le _)

/-- **Isometry groups of determinant one.** The group of isometries of determinant one of an
invertible matrix `J`, special orthogonal when `J` is symmetric, is a group of fixed and inverted
units up to components. -/
theorem isFixedInvertedUnitsUpToComponent_pointsSubgroup_inf_ker_det (J : GL n ℂ) :
    (pointsSubgroup (J : Matrix n n ℂ) ⊓
      (GeneralLinearGroup.det : GL n ℂ →* ℂˣ).ker).IsFixedInvertedUnitsUpToComponent :=
  isFixedInvertedUnitsUpToComponent_of_le_pointsSubgroup inf_le_left
    (le_inf (Subgroup.ambientConnectedComponentOfOne_le _)
      (ambientConnectedComponentOfOne_pointsSubgroup_le_ker_det (isUnits_det_units J).ne_zero))

end FixedInvertedUnits

end TauCeti.ConstantForm
