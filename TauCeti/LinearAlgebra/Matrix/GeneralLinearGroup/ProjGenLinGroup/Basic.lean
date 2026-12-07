/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Classes of matrices in `PGL(n, R)`

Two invertible matrices have the same class in `PGL(n, R)` exactly when they differ by a scalar
unit, `Matrix.ProjGenLinGroup.mk_eq_mk_iff`. This file records two consequences phrased with
scalar multiples of matrices rather than products with scalar matrices.

## Main statements

* `Matrix.ProjGenLinGroup.exists_mul_eq_smul_mul_of_commute`: matrices whose classes in `PGL`
  commute, commute up to a scalar.
* `Matrix.ProjGenLinGroup.mk_eq_mk_of_val_eq_smul`: over a field, an invertible matrix that is a
  scalar multiple of another has the same class.
-/

public section

open Matrix

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two invertible matrices whose classes in `PGL(n, R)` commute, commute up to a scalar. -/
theorem exists_mul_eq_smul_mul_of_commute {R : Type*} [CommRing R] {X Y : GL n R}
    (h : Commute (mk X) (mk Y)) :
    ∃ c : R, (X : Matrix n n R) * Y = c • ((Y : Matrix n n R) * X) := by
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.1
    (by rw [map_mul, map_mul]; exact h.eq.symm : mk (Y * X) = mk (X * Y))
  refine ⟨(u : R), ?_⟩
  rw [← Units.val_mul, ← hu]
  simp [Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]

/-- An invertible matrix that is a scalar multiple of another has the same class in
`PGL(n, K)`. -/
theorem mk_eq_mk_of_val_eq_smul {K : Type*} [Field K] {X Y : GL n K} {c : K}
    (h : (X : Matrix n n K) = c • (Y : Matrix n n K)) : mk X = mk Y := by
  -- Over the empty index type `GL n K` is trivial; otherwise `c ≠ 0` as `X` is invertible.
  rcases isEmpty_or_nonempty n with hn | hn
  · exact congrArg mk (Subsingleton.elim X Y)
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact not_isUnit_zero (h ▸ X.isUnit)
  refine mk_eq_mk_iff.2 ⟨(Units.mk0 c hc)⁻¹, Units.ext ?_⟩
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, h, Units.val_inv_eq_inv_val, Units.val_mk0]
  simp [Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal, smul_smul, hc]

end Matrix.ProjGenLinGroup
