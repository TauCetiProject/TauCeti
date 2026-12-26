/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.Topology.Algebra.Group.Connected

/-!
# The topology of the matrix group preserving a constant form

For a square matrix `C` over a topological commutative ring `R`, the group
`TauCeti.ConstantForm.pointsSubgroup C` of invertible matrices `g` with `g C gᵀ = C` is a
topological group. If `det C` is invertible and `R` is a `T₁` space without zero divisors, the
determinant takes only the values `1` and `-1` on this group, so it is constant on the identity
component.

## Main results

* `TauCeti.ConstantForm.ambientConnectedComponentOfOne_pointsSubgroup_le_ker_det`: the identity
  component of the group preserving `C` consists of matrices of determinant one.
-/

public section

open Matrix

namespace TauCeti.ConstantForm

/-- The identity component of the isometry group of a matrix with invertible determinant consists of
matrices of determinant one. -/
theorem ambientConnectedComponentOfOne_pointsSubgroup_le_ker_det {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [NoZeroDivisors R] [TopologicalSpace R]
    [IsTopologicalRing R] [T1Space R] {C : Matrix ι ι R} (hC : IsUnit C.det) :
    (pointsSubgroup C).ambientConnectedComponentOfOne ≤
      (GeneralLinearGroup.det : GL ι R →* Rˣ).ker := by
  have hdet : Set.MapsTo (fun g : GL ι R ↦ (g : Matrix ι ι R).det)
      (pointsSubgroup C).ambientConnectedComponentOfOne {1, -1} :=
    fun g hg ↦ mul_self_eq_one_iff.mp <| det_mul_self_eq_one_of_mul_mul_transpose_eq hC
      ((mem_pointsSubgroup_iff g).mp (Subgroup.ambientConnectedComponentOfOne_le _ hg))
  intro g hg
  ext
  simpa using (Subgroup.isPreconnected_ambientConnectedComponentOfOne _).constant_of_mapsTo
    (Set.toFinite {1, -1}).isDiscrete (by fun_prop) hdet hg (one_mem _)

end TauCeti.ConstantForm
