/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Invertible matrices over a local ring and their reductions

A square matrix over a local ring is invertible if and only if its reduction modulo the maximal
ideal is. In particular a matrix that is the identity modulo the maximal ideal is invertible.

## Main results

* `Matrix.isUnit_det_map_residue_iff`: the determinant is a unit if and only if the determinant of
  the reduction is.
* `Matrix.isUnit_det_of_forall_sub_one_apply_mem`: the determinant of a matrix that is the identity
  modulo the maximal ideal is a unit.
-/

public section

open IsLocalRing

namespace Matrix

variable {R n : Type*} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n]

/-- Over a local ring, reducing a square matrix modulo the maximal ideal has unit determinant if
and only if the matrix itself has unit determinant. -/
theorem isUnit_det_map_residue_iff (M : Matrix n n R) :
    IsUnit (M.map (residue R)).det ↔ IsUnit M.det := by
  rw [← isUnit_map_iff (residue R), RingHom.map_det, RingHom.mapMatrix_apply]

variable {A : Matrix n n R}

/-- A matrix over a local ring that is the identity modulo the maximal ideal is invertible. -/
theorem isUnit_det_of_forall_sub_one_apply_mem
    (hA : ∀ i j, A i j - (1 : Matrix n n R) i j ∈ maximalIdeal R) : IsUnit A.det := by
  have hmap : A.map (residue R) = 1 := by
    rw [← Matrix.map_one (residue R) (map_zero _) (map_one _)]
    ext i j
    rw [map_apply, map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hA i j
  rw [← isUnit_det_map_residue_iff, hmap, det_one]
  exact isUnit_one

end Matrix
