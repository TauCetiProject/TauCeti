/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.OpUnitBall
public import TauCeti.LinearAlgebra.Matrix.NewtonSchulz
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# Norm bounds for one cubic Newton–Schulz step

The cubic Newton–Schulz step `Ψ A = ½ A (3 - Aᵀ A)` (`Matrix.newtonSchulz`) on real rectangular
matrices sends the Gram defect `E = 1 - Aᵀ A` to `E² (3 + E) / 4`. This file turns that identity
into norm bounds. Operator norms are Euclidean operator norms of `Matrix.toEuclideanLin`, and
`‖·‖` on matrices is the Frobenius norm.

* If `‖A‖_op ≤ 2`, then `Ψ A` is a contraction: `‖Ψ A‖_op ≤ 1`. The singular values `t ≤ 2` of
  `A` become `(3 t - t³) / 2 ∈ [-1, 1]`.
* If `‖A‖_op² ≤ 8`, the Frobenius norm of the defect is at most squared:
  `‖1 - (Ψ A)ᵀ (Ψ A)‖ ≤ ‖1 - Aᵀ A‖²`. This is the non-strict form of the Newton–Schulz defect
  inequality of Higham and Schreiber, as quoted by Su and Huang.

These bounds are then applied to a step `A = Y + Z` from a matrix `Y` with `‖Y‖_op ≤ 1`, which
need not have orthonormal columns, along a direction `Z` with `Yᵀ Z + Zᵀ Y = 0`. Such a step
satisfies `‖Y + Z‖_op² ≤ ‖Y‖_op² + ‖Z‖_op²`
(`Matrix.l2_opNorm_add_sq_le_of_conjTranspose_mul_add_conjTranspose_mul_eq_zero`). If
`‖Z‖_op² ≤ 3`, then `Ψ (Y + Z)` is again a contraction, and if `‖Z‖_op² ≤ 7`, its defect is at
most `(‖1 - Yᵀ Y‖ + ‖Z‖²)²`. No bound on the defect of `Y` itself is needed. This is the one-step
estimate behind gradient methods on the Stiefel manifold that replace the polar retraction by a
single Newton–Schulz step and let the iterates leave the manifold.

## Main statements

* `Matrix.opNorm_newtonSchulz_le_one`: `‖A‖_op ≤ 2 → ‖Ψ A‖_op ≤ 1`.
* `Matrix.frobenius_norm_one_sub_transpose_newtonSchulz_mul_self_le`:
  `‖A‖_op² ≤ 8 → ‖1 - (Ψ A)ᵀ (Ψ A)‖ ≤ ‖1 - Aᵀ A‖²`.
* `Matrix.opNorm_newtonSchulz_add_le_one_of_tangent` and
  `Matrix.frobenius_norm_one_sub_transpose_newtonSchulz_add_mul_self_le_of_tangent`: the two
  bounds for a tangent step `Y + Z`.
* The final two estimates bound the correction and the next defect for tangent steps
  of Frobenius norm at most one half from the operator-norm unit ball.

## References

* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel
  manifold with one Newton–Schulz iteration*, arXiv:2608.22774v1, Section 7, Equation (70),
  which quotes the Newton–Schulz defect inequality of N. J. Higham and R. S. Schreiber.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **The Newton–Schulz step maps the operator-norm ball of radius `2` into the unit ball.** If
the Euclidean operator norm of `A` is at most `2`, then that of `newtonSchulz A` is at most `1`. -/
theorem opNorm_newtonSchulz_le_one {A : Matrix m n ℝ}
    (hA : ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 2) :
    ‖(toEuclideanLin (newtonSchulz A)).toContinuousLinearMap‖ ≤ 1 := by
  have hA4 : ‖(toEuclideanLin A).toContinuousLinearMap‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (toEuclideanLin A).toContinuousLinearMap]
  have h4 : ((4 : ℝ) • 1 - Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (norm_toContinuousLinearMap_toEuclideanLin_sq_le_iff_posSemidef (by norm_num)).1 hA4
  have hE : (1 - Aᵀ * A).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_one.sub (isHermitian_conjTranspose_mul_self A)
  -- The defect after the step is `E (4 - Aᵀ A) E / 4` with `E = 1 - Aᵀ A` self-adjoint.
  have hdefect : (1 : ℝ) • 1 - (newtonSchulz A)ᵀ * newtonSchulz A =
      ⅟(2 : ℝ) ^ 2 • ((1 - Aᵀ * A)ᴴ * ((4 : ℝ) • 1 - Aᵀ * A) * (1 - Aᵀ * A)) := by
    rw [one_smul, one_sub_transpose_newtonSchulz_mul_self, hE.eq, ofNat_smul_eq_nsmul ℝ 4,
      nsmul_one, Nat.cast_ofNat]
    congr 1
    noncomm_ring
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((norm_toContinuousLinearMap_toEuclideanLin_sq_le_iff_posSemidef zero_le_one).2 ?_)
  rw [conjTranspose_eq_transpose_of_trivial, hdefect]
  exact (h4.conjTranspose_mul_mul_same _).smul (by positivity)

/-- **The Newton–Schulz defect inequality.** If the Euclidean operator norm of `A` satisfies
`‖A‖_op² ≤ 8`, the Frobenius norm of the Gram defect after one Newton–Schulz step is at most
the square of the Frobenius norm of the defect before it:
`‖1 - (Ψ A)ᵀ (Ψ A)‖ ≤ ‖1 - Aᵀ A‖²`. -/
theorem frobenius_norm_one_sub_transpose_newtonSchulz_mul_self_le {A : Matrix m n ℝ}
    (hA : ‖(toEuclideanLin A).toContinuousLinearMap‖ ^ 2 ≤ 8) :
    ‖1 - (newtonSchulz A)ᵀ * newtonSchulz A‖ ≤ ‖1 - Aᵀ * A‖ ^ 2 := by
  classical
  -- The defect after the step is `M E²`, with `E = 1 - Aᵀ A` and `M = (3 + E) / 4`.
  have hdefect : 1 - (newtonSchulz A)ᵀ * newtonSchulz A =
      (⅟(2 : ℝ) ^ 2 • (3 + (1 - Aᵀ * A))) * ((1 - Aᵀ * A) * (1 - Aᵀ * A)) := by
    have hc : Commute ((1 - Aᵀ * A) ^ 2) (3 + (1 - Aᵀ * A)) :=
      (Commute.ofNat_right _ 3).add_right ((Commute.refl _).pow_left 2)
    rw [one_sub_transpose_newtonSchulz_mul_self, smul_mul_assoc, hc.eq, sq (1 - Aᵀ * A)]
  -- Since `‖Aᵀ‖_op² ≤ 8`, the matrix `8 - A Aᵀ` is positive semidefinite.
  have h8 : ((8 : ℝ) • 1 - Aᵀᵀ * Aᵀ).PosSemidef := by
    have hAt : ‖(toEuclideanLin Aᵀ).toContinuousLinearMap‖ ^ 2 ≤ 8 := by
      rwa [norm_toContinuousLinearMap_toEuclideanLin, l2_opNorm_transpose,
        ← norm_toContinuousLinearMap_toEuclideanLin]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (norm_toContinuousLinearMap_toEuclideanLin_sq_le_iff_posSemidef (by norm_num)).1 hAt
  have hE : (1 - Aᵀ * A).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_one.sub (isHermitian_conjTranspose_mul_self A)
  -- Hence `1 - M² = Aᵀ (8 - A Aᵀ) A / 16` is positive semidefinite, so `M` is a contraction.
  have hM2 : ((1 : Matrix n n ℝ)ᴴ * 1 -
      (⅟(2 : ℝ) ^ 2 • (3 + (1 - Aᵀ * A)))ᴴ * (⅟(2 : ℝ) ^ 2 • (3 + (1 - Aᵀ * A)))).PosSemidef := by
    have hid : (1 : Matrix n n ℝ)ᴴ * 1 -
        (⅟(2 : ℝ) ^ 2 • (3 + (1 - Aᵀ * A)))ᴴ * (⅟(2 : ℝ) ^ 2 • (3 + (1 - Aᵀ * A))) =
        ⅟(2 : ℝ) ^ 4 • (Aᴴ * ((8 : ℝ) • 1 - Aᵀᵀ * Aᵀ) * A) := by
      rw [conjTranspose_one, conjTranspose_smul, conjTranspose_add, conjTranspose_ofNat, hE.eq,
        star_trivial,
        conjTranspose_eq_transpose_of_trivial, transpose_transpose,
        show (3 : Matrix n n ℝ) = (3 : ℝ) • 1 by
          rw [ofNat_smul_eq_nsmul ℝ 3, nsmul_one, Nat.cast_ofNat]]
      simp only [smul_add, smul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, invOf_eq_inv]
      module
    rw [hid]
    exact (h8.conjTranspose_mul_mul_same A).smul (by positivity)
  rw [hdefect]
  calc _ ≤ ‖1 * ((1 - Aᵀ * A) * (1 - Aᵀ * A))‖ :=
        frobenius_norm_mul_le_norm_mul_of_posSemidef_conjTranspose_mul_self_sub _ hM2
    _ ≤ ‖1 - Aᵀ * A‖ ^ 2 := by
        rw [Matrix.one_mul, sq]
        exact frobenius_norm_mul _ _

/-- **One Newton–Schulz step from a contraction stays a contraction.** Let `‖Y‖_op ≤ 1`, where
`Y` need not have orthonormal columns, and let `Z` satisfy `Yᵀ Z + Zᵀ Y = 0` and
`‖Z‖_op² ≤ 3`. Then `‖Ψ (Y + Z)‖_op ≤ 1`. -/
theorem opNorm_newtonSchulz_add_le_one_of_tangent {Y Z : Matrix m n ℝ}
    (hYZ : Yᵀ * Z + Zᵀ * Y = 0) (hY : ‖(toEuclideanLin Y).toContinuousLinearMap‖ ≤ 1)
    (hZ : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 ≤ 3) :
    ‖(toEuclideanLin (newtonSchulz (Y + Z))).toContinuousLinearMap‖ ≤ 1 := by
  have h := l2_opNorm_add_sq_le_of_conjTranspose_mul_add_conjTranspose_mul_eq_zero
    (X := Y) (Y := Z) (by simpa only [conjTranspose_eq_transpose_of_trivial] using hYZ)
  simp only [← norm_toContinuousLinearMap_toEuclideanLin] at h
  refine opNorm_newtonSchulz_le_one ?_
  nlinarith [norm_nonneg (toEuclideanLin Y).toContinuousLinearMap,
    norm_nonneg (toEuclideanLin (Y + Z)).toContinuousLinearMap]

/-- A tangent step increases the Gram defect by at most the squared step length. -/
theorem frobenius_norm_one_sub_transpose_add_mul_self_le_of_tangent
    {Y Z : Matrix m n ℝ} (hYZ : Yᵀ * Z + Zᵀ * Y = 0) :
    ‖1 - (Y + Z)ᵀ * (Y + Z)‖ ≤ ‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2 := by
  rw [Y.transpose_add_mul_self_eq_add_of_tangent hYZ, ← sub_sub, sq]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  simpa only [frobenius_norm_transpose] using frobenius_norm_mul Zᵀ Z

/-- **The defect after one Newton–Schulz step along a tangent direction.** Let `‖Y‖_op ≤ 1`,
where `Y` need not have orthonormal columns, and let `Z` satisfy `Yᵀ Z + Zᵀ Y = 0` and
`‖Z‖_op² ≤ 7`. Then, in Frobenius norm,
`‖1 - (Ψ (Y + Z))ᵀ Ψ (Y + Z)‖ ≤ (‖1 - Yᵀ Y‖ + ‖Z‖²)²`. No bound on the defect `1 - Yᵀ Y` is
needed. -/
theorem frobenius_norm_one_sub_transpose_newtonSchulz_add_mul_self_le_of_tangent
    {Y Z : Matrix m n ℝ} (hYZ : Yᵀ * Z + Zᵀ * Y = 0)
    (hY : ‖(toEuclideanLin Y).toContinuousLinearMap‖ ≤ 1)
    (hZ : ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2 ≤ 7) :
    ‖1 - (newtonSchulz (Y + Z))ᵀ * newtonSchulz (Y + Z)‖ ≤ (‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2) ^ 2 := by
  have h := l2_opNorm_add_sq_le_of_conjTranspose_mul_add_conjTranspose_mul_eq_zero
    (X := Y) (Y := Z) (by simpa only [conjTranspose_eq_transpose_of_trivial] using hYZ)
  simp only [← norm_toContinuousLinearMap_toEuclideanLin] at h
  refine (frobenius_norm_one_sub_transpose_newtonSchulz_mul_self_le ?_).trans
    (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  · nlinarith [norm_nonneg (toEuclideanLin Y).toContinuousLinearMap]
  exact frobenius_norm_one_sub_transpose_add_mul_self_le_of_tangent hYZ

open TauCeti

variable {Y : Matrix m n ℝ}

/-- The cubic correction is controlled by the original defect and the squared step length. -/
theorem frobenius_norm_newtonSchulz_add_sub_sub_le {Z : Matrix m n ℝ}
    (hYZ : Yᵀ * Z + Zᵀ * Y = 0) (hY : Y ∈ opUnitBall m n) (hZ : ‖Z‖ ≤ 1 / 2) :
    ‖newtonSchulz (Y + Z) - Y - Z‖ ≤ 3 / 4 * (‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2) := by
  let E := 1 - (Y + Z)ᵀ * (Y + Z)
  have hE := frobenius_norm_one_sub_transpose_add_mul_self_le_of_tangent hYZ
  have hb : ‖(Y + Z) * E‖ ≤ 3 / 2 * ‖E‖ := by
    rw [Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have h := add_le_add (frobenius_norm_mul_le_of_mem_opUnitBall hY E)
      (frobenius_norm_mul Z E)
    linarith [mul_le_mul_of_nonneg_right hZ (norm_nonneg E)]
  rw [newtonSchulz_eq_add_half_defect, ← sub_add_eq_sub_sub, add_sub_cancel_left,
    norm_smul, invOf_eq_inv, norm_inv, Real.norm_of_nonneg (by norm_num)]
  dsimp only [E] at hb
  linarith

/-- A tangent step of Frobenius norm at most one half, followed by one Newton–Schulz
correction, preserves the operator-norm unit ball and squares the defect bound. -/
theorem newtonSchulz_add_mem_opUnitBall_and_defect_le_of_tangent
    {Z : Matrix m n ℝ} (hY : Y ∈ opUnitBall m n)
    (hYZ : Yᵀ * Z + Zᵀ * Y = 0) (hZ : ‖Z‖ ≤ 1 / 2) :
    newtonSchulz (Y + Z) ∈ opUnitBall m n ∧
      ‖1 - (newtonSchulz (Y + Z))ᵀ * newtonSchulz (Y + Z)‖ ≤
        (‖1 - Yᵀ * Y‖ + ‖Z‖ ^ 2) ^ 2 := by
  have hop := mem_opUnitBall.mp (mem_opUnitBall_of_frobenius_norm_le_one
    (hZ.trans (by norm_num)))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hop 2
  exact ⟨mem_opUnitBall.mpr (opNorm_newtonSchulz_add_le_one_of_tangent hYZ
    (mem_opUnitBall.mp hY) (by linarith)),
    frobenius_norm_one_sub_transpose_newtonSchulz_add_mul_self_le_of_tangent hYZ
      (mem_opUnitBall.mp hY) (by linarith)⟩

end Matrix
