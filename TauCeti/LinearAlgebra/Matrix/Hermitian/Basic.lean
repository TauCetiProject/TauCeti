/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.CharP.Invertible

/-!
# Hermitian matrices over `RCLike` fields

A diagonal matrix with real entries is Hermitian after scalar inclusion into any `RCLike`
field. This supplies Hermiticity witnesses for real diagonal perturbations. The self-adjoint part
`(X + Xᴴ) / 2` of a matrix is Hermitian (`Matrix.isHermitian_selfAdjointPart`), and a skew-Hermitian
matrix `Xᴴ = -X` has purely imaginary diagonal entries
(`Matrix.re_apply_self_eq_zero_of_conjTranspose_eq_neg`). A Hermitian matrix over a singleton
index type, such as a `1 × 1` matrix, is the real scalar given by the real part of its unique entry
(`Matrix.IsHermitian.eq_algebraMap_re`). Over any star additive monoid, the diagonal part
`diagonal A.diag` of a Hermitian matrix `A` is Hermitian (`Matrix.IsHermitian.diagonal_diag`).
-/

public section

namespace Matrix

/-- A real diagonal matrix is Hermitian over any `RCLike` field. -/
@[simp]
theorem isHermitian_diagonal_ofReal {n 𝕜 : Type*} [DecidableEq n] [RCLike 𝕜]
    (d : n → ℝ) : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  simp [isHermitian_diagonal_iff, isSelfAdjoint_iff]

/-- The diagonal part `diagonal A.diag` of a Hermitian matrix `A` is Hermitian. -/
theorem IsHermitian.diagonal_diag {n α : Type*} [DecidableEq n] [AddMonoid α] [StarAddMonoid α]
    {A : Matrix n n α} (hA : A.IsHermitian) : (diagonal A.diag).IsHermitian :=
  isHermitian_diagonal_iff.2 fun i ↦ by
    rw [isSelfAdjoint_iff, diag_apply]
    exact hA.apply i i

/-- The self-adjoint part `(X + Xᴴ) / 2` of a matrix is Hermitian. -/
theorem isHermitian_selfAdjointPart {n 𝕜 : Type*} [RCLike 𝕜] (X : Matrix n n 𝕜) :
    (selfAdjointPart ℝ X : Matrix n n 𝕜).IsHermitian :=
  (selfAdjoint.isSelfAdjoint (x := selfAdjointPart ℝ X)).isHermitian

/-- A skew-Hermitian matrix `Xᴴ = -X` over an `RCLike` field has purely imaginary diagonal
entries (`RCLike.re (X i i) = 0`). -/
theorem re_apply_self_eq_zero_of_conjTranspose_eq_neg {𝕜 ι : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : Xᴴ = -X) (i : ι) :
    RCLike.re (X i i) = 0 := by
  have h : star (X i i) = -X i i := by
    simpa [conjTranspose_apply] using congrFun (congrFun hX i) i
  have hre := congrArg RCLike.re h
  simp only [RCLike.star_def, RCLike.conj_re, map_neg] at hre
  exact self_eq_neg.mp hre

/-- A Hermitian matrix over a singleton index type, such as a `1 × 1` matrix, is the real scalar
given by the real part of its unique entry. -/
theorem IsHermitian.eq_algebraMap_re {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Unique n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = algebraMap ℝ (Matrix n n 𝕜) (RCLike.re (A default default)) := by
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simpa [algebraMap_matrix_apply] using (RCLike.conj_eq_iff_re.1 (hA.apply default default)).symm

end Matrix
