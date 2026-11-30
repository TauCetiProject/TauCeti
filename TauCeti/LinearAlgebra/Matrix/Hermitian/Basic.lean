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
field (`Matrix.isHermitian_diagonal_ofReal`), and conjugating it by `diagonal (fun k ↦ √(q k))`
scales each entry by `q k` when `0 ≤ q k`
(`Matrix.conjTranspose_diagonal_sqrt_mul_diagonal_mul_diagonal_sqrt`). The self-adjoint part
`(X + Xᴴ) / 2` of a matrix is Hermitian (`Matrix.isHermitian_selfAdjointPart`), and a skew-Hermitian
matrix `Xᴴ = -X` has purely imaginary diagonal entries
(`Matrix.re_apply_self_eq_zero_of_conjTranspose_eq_neg`).
-/

public section

namespace Matrix

/-- A real diagonal matrix is Hermitian over any `RCLike` field. -/
@[simp]
theorem isHermitian_diagonal_ofReal {n 𝕜 : Type*} [DecidableEq n] [RCLike 𝕜]
    (d : n → ℝ) : (diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  simp [isHermitian_diagonal_iff, isSelfAdjoint_iff]

/-- Conjugating a real diagonal matrix `diagonal (fun k ↦ (d k : 𝕜))` by
`diagonal (fun k ↦ (√(q k) : 𝕜))` scales each diagonal entry by `q k` when `0 ≤ q k`. -/
theorem conjTranspose_diagonal_sqrt_mul_diagonal_mul_diagonal_sqrt {ι 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {d q : ι → ℝ} (hq : ∀ k, 0 ≤ q k) :
    (diagonal fun k ↦ (√(q k) : 𝕜))ᴴ * diagonal (fun k ↦ (d k : 𝕜)) *
        diagonal (fun k ↦ (√(q k) : 𝕜)) = diagonal fun k ↦ (d k : 𝕜) * (q k : 𝕜) := by
  have hS_conj : (diagonal fun k ↦ (√(q k) : 𝕜))ᴴ = diagonal fun k ↦ (√(q k) : 𝕜) :=
    (Matrix.isHermitian_diagonal_ofReal (𝕜 := 𝕜) fun k ↦ √(q k)).eq
  rw [hS_conj, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  ext k
  rw [mul_comm (√(q k) : 𝕜), mul_assoc, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hq k)]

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

end Matrix
