/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Algebra.Ring.CayleyChart
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Cayley coordinate of triangular matrices

The Cayley coordinate `TauCeti.cayleyCoord 1`, `x ↦ (1 - x)(1 + x)⁻¹`, exchanges strictly upper
triangular and upper unitriangular matrices, provided `2` is invertible for the second direction.

## Main results

* `Matrix.isUpperUnitriangular_cayleyCoord_one_of_isUpperTriangular_of_diag_eq_zero`: the Cayley
  coordinate of a strictly upper triangular matrix is upper unitriangular.
* `Matrix.isUnit_two_of_isUnit`: `2` is a unit in the matrix ring when it is one in the base ring.
* `Matrix.IsUpperUnitriangular.isUnit_one_add`: for upper unitriangular `u` and `2` a unit,
  `1 + u` is invertible.
* `Matrix.IsUpperUnitriangular.isUpperTriangular_cayleyCoord_one`,
  `Matrix.IsUpperUnitriangular.cayleyCoord_one_apply_diag`: the Cayley coordinate of an upper
  unitriangular matrix is strictly upper triangular when `2` is a unit.
-/

public section

open TauCeti

namespace Matrix

variable {n R : Type*} [Fintype n] [LinearOrder n]

/-- **The Cayley coordinate of a strictly upper triangular matrix is upper unitriangular.** -/
theorem isUpperUnitriangular_cayleyCoord_one_of_isUpperTriangular_of_diag_eq_zero [Ring R]
    {Y : Matrix n n R} (hY : Y.IsUpperTriangular) (hd : ∀ i, Y i i = 0) :
    (cayleyCoord 1 Y).IsUpperUnitriangular := by
  have h1 : (1 - Y).IsUpperUnitriangular := (isUpperUnitriangular_iff _).mpr
    ⟨blockTriangular_one.sub hY, fun i ↦ by rw [Matrix.sub_apply, one_apply_eq, hd, sub_zero]⟩
  rw [cayleyCoord_one_eq_mul_geom_sum
    (pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hY hd)]
  exact h1.mul (isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero hY.neg
    fun i ↦ by rw [Matrix.neg_apply, hd, neg_zero])

/-- `2` is a unit in the matrix ring when it is one in the base ring. -/
theorem isUnit_two_of_isUnit [CommSemiring R] (h2 : IsUnit (2 : R)) :
    IsUnit (2 : Matrix n n R) := by
  rw [← map_ofNat (algebraMap R (Matrix n n R)) 2]
  exact h2.map _

variable [CommRing R] {u : Matrix n n R}

/-- For an upper unitriangular `u`, `1 + u` is invertible when `2` is a unit. -/
theorem IsUpperUnitriangular.isUnit_one_add (hu : u.IsUpperUnitriangular)
    (h2 : IsUnit (2 : R)) : IsUnit (1 + u) := by
  have h := hu.isNilpotent_sub_one.isUnit_add_left_of_commute (isUnit_two_of_isUnit h2)
    (Commute.ofNat_right _ 2)
  rwa [← one_add_one_eq_two, add_assoc, add_sub_cancel] at h

/-- The Cayley coordinate of an upper unitriangular matrix is upper triangular when `2` is a
unit. -/
theorem IsUpperUnitriangular.isUpperTriangular_cayleyCoord_one (hu : u.IsUpperUnitriangular)
    (h2 : IsUnit (2 : R)) : (cayleyCoord 1 u).IsUpperTriangular := by
  have hinv : (Ring.inverse (1 + u)).IsUpperTriangular := by
    let _ := (hu.isUnit_one_add h2).invertible
    rw [← nonsing_inv_eq_ringInverse]
    exact blockTriangular_inv_of_blockTriangular (blockTriangular_one.add hu.isUpperTriangular)
  rw [cayleyCoord_one_eq_ringInverse_mul]
  exact hinv.mul (blockTriangular_one.sub hu.isUpperTriangular)

/-- The Cayley coordinate of an upper unitriangular matrix has zero diagonal when `2` is a
unit. -/
theorem IsUpperUnitriangular.cayleyCoord_one_apply_diag (hu : u.IsUpperUnitriangular)
    (h2 : IsUnit (2 : R)) (i : n) : cayleyCoord 1 u i i = 0 := by
  have h1 : (1 + u) * cayleyCoord 1 u = 1 - u := one_add_mul_cayleyCoord_one (hu.isUnit_one_add h2)
  have h := congrFun (congrFun h1 i) i
  rw [mul_apply_diag_of_isUpperTriangular (blockTriangular_one.add hu.isUpperTriangular)
    (hu.isUpperTriangular_cayleyCoord_one h2), Matrix.add_apply, Matrix.sub_apply, one_apply_eq,
    hu.apply_diag, sub_self, one_add_one_eq_two] at h
  exact h2.mul_right_eq_zero.mp h

end Matrix
