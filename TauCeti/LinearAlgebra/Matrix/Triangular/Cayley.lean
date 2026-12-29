/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Algebra.Ring.CayleyChart
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Algebra.NatCast

/-!
# The Cayley coordinate of triangular matrices

The Cayley coordinate `TauCeti.cayleyCoord 1`, `x ↦ (1 - x)(1 + x)⁻¹`, exchanges strictly upper
triangular and upper unitriangular matrices, provided `2` is invertible for the second direction.

## Main results

* `Matrix.isUpperUnitriangular_cayleyCoord_one_of_isUpperTriangular_of_diag_eq_zero`: the Cayley
  coordinate of a strictly upper triangular matrix is upper unitriangular.
* `Matrix.IsUpperUnitriangular.isUnit_one_add`: for upper unitriangular `u` and `2` a unit,
  `1 + u` is invertible.
* `Matrix.IsUpperUnitriangular.isUpperTriangular_cayleyCoord_one`,
  `Matrix.IsUpperUnitriangular.cayleyCoord_one_apply_diag`: the Cayley coordinate of an upper
  unitriangular matrix is strictly upper triangular when `2` is a unit.
* `Matrix.RaisesDegree.cayleyCoord_one`, `Matrix.RaisesDegree.cayleyCoord_one_sub_one`: the
  corresponding degree bounds on the Cayley coordinate for a grading of the indices.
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

variable [CommRing R] {u : Matrix n n R}

/-- For an upper unitriangular `u`, `1 + u` is invertible when `2` is a unit. -/
theorem IsUpperUnitriangular.isUnit_one_add (hu : u.IsUpperUnitriangular)
    (h2 : IsUnit (2 : R)) : IsUnit (1 + u) := by
  have h := hu.isNilpotent_sub_one.isUnit_add_left_of_commute h2.ofNat_of_algebra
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
  have hdiag := congrFun (IsUpperTriangular.diag_mul (blockTriangular_one.add hu.isUpperTriangular)
    (hu.isUpperTriangular_cayleyCoord_one h2)) i
  simp only [Pi.mul_apply, diag_apply] at hdiag
  rw [hdiag, Matrix.add_apply, Matrix.sub_apply, one_apply_eq,
    hu.apply_diag, sub_self, one_add_one_eq_two] at h
  exact h2.mul_right_eq_zero.mp h

section RaisesDegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {deg : ι → ℤ} {d : ℤ} {M : Matrix ι ι R}

/-- If `M - 1` raises the degree by at least `d ≥ 0`, then so does the Cayley coordinate of `M`. -/
theorem RaisesDegree.cayleyCoord_one (hM : (M - 1).RaisesDegree deg d) (hd : 0 ≤ d) :
    (cayleyCoord 1 M).RaisesDegree deg d := by
  rw [cayleyCoord_def, ← nonsing_inv_eq_ringInverse, ← neg_sub]
  simpa only [add_zero] using hM.neg.mul
    ((raisesDegree_one deg le_rfl).add (hM.mono hd).of_sub_one).inv

/-- If `M` raises the degree by at least `d ≥ 0`, then its Cayley coordinate differs from the
identity by a matrix that raises the degree by at least `d`. -/
theorem RaisesDegree.cayleyCoord_one_sub_one (hM : M.RaisesDegree deg d) (hd : 0 ≤ d) :
    (cayleyCoord 1 M - 1).RaisesDegree deg d := by
  have hden := ((raisesDegree_one deg le_rfl).add (hM.mono hd)).inv
  rcases hd.eq_or_lt with rfl | hd'
  · rw [cayleyCoord_def, ← nonsing_inv_eq_ringInverse]
    exact (((raisesDegree_one deg le_rfl).sub hM).mul hden).sub (raisesDegree_one deg le_rfl)
  have hunit := (hM.isNilpotent hd').isUnit_one_add
  have h : cayleyCoord 1 M - 1 = (-M - M) * (1 + M)⁻¹ := calc
    _ = ((1 - M) - (1 + M)) * (1 + M)⁻¹ := by
      rw [cayleyCoord_def, ← nonsing_inv_eq_ringInverse]
      conv_rhs => rw [sub_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)]
    _ = _ := by congr 1; abel
  rw [h]
  simpa only [add_zero] using (hM.neg.sub hM).mul hden

end RaisesDegree

end Matrix
