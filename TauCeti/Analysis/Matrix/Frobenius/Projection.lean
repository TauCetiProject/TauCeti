/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Frobenius norms of orthogonal projections

For `U` with orthonormal columns, `Uᴴ * U = 1`, a matrix `A` splits orthogonally into its
coordinates `Uᴴ * A` in the range of `U` and the residual `A - U * (Uᴴ * A)`.

For star projections `P` and `Q` (self-adjoint idempotent matrices over `ℝ` or `ℂ`), the squared
Frobenius norm of `P` is its rank, and the parts `P - Q P` and `Q - Q P`, where the two ranges fail
to overlap, satisfy the rank balance `‖P - Q P‖² + rank Q = ‖Q - Q P‖² + rank P`. When `P`
commutes with `X Xᴴ`, the residuals of projecting the columns of `X` satisfy the exchange identity
`‖X - Q X‖² + ‖Q X - Q P X‖² = ‖X - P X‖² + ‖P X - Q P X‖²`. Together they compare the residual
left by `P` with that left by a projection `Q` of no larger rank.

## Main statements

* `Matrix.frobenius_norm_sq_eq_add_of_conjTranspose_mul_self_eq_one`: for `Uᴴ * U = 1`,
  `‖A‖² = ‖Uᴴ * A‖² + ‖A - U * (Uᴴ * A)‖²`.
* `IsStarProjection.frobenius_norm_sq_eq_rank`: `‖P‖² = rank P`.
* `IsStarProjection.frobenius_norm_sub_mul_sq_add_rank`:
  `‖P - Q P‖² + rank Q = ‖Q - Q P‖² + rank P`.
* `IsStarProjection.frobenius_norm_sub_mul_sq_add_of_commute`: if `P` commutes with `X Xᴴ`, then
  `‖X - Q X‖² + ‖Q X - Q P X‖² = ‖X - P X‖² + ‖P X - Q P X‖²`.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Pythagoras for orthonormal columns**: for `U` with `Uᴴ * U = 1`, a matrix `A` splits into
its coordinates `Uᴴ * A` in the range of `U` and the orthogonal residual `A - U * (Uᴴ * A)`. -/
theorem frobenius_norm_sq_eq_add_of_conjTranspose_mul_self_eq_one {l : Type*} [Fintype l]
    [DecidableEq m] {U : Matrix l m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix l n 𝕜) :
    ‖A‖ ^ 2 = ‖Uᴴ * A‖ ^ 2 + ‖A - U * (Uᴴ * A)‖ ^ 2 := by
  have h := (U.isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one
    hU).frobenius_norm_sq_eq_add A
  rwa [Matrix.mul_assoc, frobenius_norm_mul_of_conjTranspose_mul_self_eq_one hU] at h

/-- The squared Frobenius norm of a star projection is its rank. -/
theorem _root_.IsStarProjection.frobenius_norm_sq_eq_rank {P : Matrix m m 𝕜}
    (hP : IsStarProjection P) : ‖P‖ ^ 2 = P.rank := by
  rw [← re_trace_conjTranspose_mul_self, ← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq,
    hP.isIdempotentElem.eq, Matrix.IsIdempotentElem.trace_eq_rank hP.isIdempotentElem,
    RCLike.natCast_re]

/-- **Rank balance** for star projections `P` and `Q`: `‖P - Q P‖² + rank Q = ‖Q - Q P‖² + rank P`.
Both sides equal `rank P + rank Q - ‖Q P‖²`. -/
theorem _root_.IsStarProjection.frobenius_norm_sub_mul_sq_add_rank {P Q : Matrix m m 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ‖P - Q * P‖ ^ 2 + Q.rank = ‖Q - Q * P‖ ^ 2 + P.rank := by
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hQh : Qᴴ = Q := hQ.isSelfAdjoint.star_eq
  have hPQ : ‖P * Q‖ = ‖Q * P‖ := by
    rw [← frobenius_norm_conjTranspose (P * Q), conjTranspose_mul, hPh, hQh]
  have hQP : ‖Q - P * Q‖ = ‖Q - Q * P‖ := by
    rw [← frobenius_norm_conjTranspose (Q - P * Q), conjTranspose_sub, conjTranspose_mul, hPh,
      hQh]
  have h1 := hQ.frobenius_norm_sq_eq_add P
  have h2 := hP.frobenius_norm_sq_eq_add Q
  rw [hP.frobenius_norm_sq_eq_rank] at h1
  rw [hQ.frobenius_norm_sq_eq_rank, hPQ, hQP] at h2
  linarith

/-- **Exchange identity.** If the star projection `P` commutes with `X Xᴴ`, then for every star
projection `Q` the residuals of projecting the columns of `X` satisfy
`‖X - Q X‖² + ‖Q X - Q P X‖² = ‖X - P X‖² + ‖P X - Q P X‖²`. -/
theorem _root_.IsStarProjection.frobenius_norm_sub_mul_sq_add_of_commute
    {P Q : Matrix m m 𝕜} (hP : IsStarProjection P) (hQ : IsStarProjection Q) {X : Matrix m n 𝕜}
    (hPX : Commute P (X * Xᴴ)) :
    ‖X - Q * X‖ ^ 2 + ‖Q * X - Q * (P * X)‖ ^ 2 =
      ‖X - P * X‖ ^ 2 + ‖P * X - Q * (P * X)‖ ^ 2 := by
  classical
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hQh : Qᴴ = Q := hQ.isSelfAdjoint.star_eq
  have hcomm : (1 - P) * X * Xᴴ * P = 0 := by
    simpa only [Matrix.mul_assoc] using (hP.mul_comm_iff_one_sub_mul_mul_eq_zero
      (isHermitian_mul_conjTranspose_self X).isSelfAdjoint).1 hPX.eq
  have hsub (R : Matrix m m 𝕜) (Y : Matrix m n 𝕜) : Y - R * Y = (1 - R) * Y := by
    rw [Matrix.sub_mul, Matrix.one_mul]
  -- `X - Q X` splits into the orthogonal parts `(1 - Q) P X` and `V = (1 - Q) (1 - P) X`.
  set V := (1 - Q) * ((1 - P) * X)
  have hsplit : X - Q * X = (1 - Q) * (P * X) + V := by
    rw [hsub, ← Matrix.mul_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have hVU : V * ((1 - Q) * (P * X))ᴴ = 0 := by
    simpa only [V, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPh, hQh,
      Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul] using
      congrArg (fun M => (1 - Q) * M * (1 - Q)) hcomm
  -- `X - P X` splits into the orthogonal parts `Q (X - P X)` and `V`.
  have hQV : ‖X - P * X‖ ^ 2 = ‖Q * X - Q * (P * X)‖ ^ 2 + ‖V‖ ^ 2 := by
    have hV : X - P * X - (Q * X - Q * (P * X)) = V := by
      simp only [V, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
    rw [hQ.frobenius_norm_sq_eq_add (X - P * X), Matrix.mul_sub, hV]
  rw [hsplit, add_comm ((1 - Q) * (P * X)),
    frobenius_norm_add_sq_of_mul_conjTranspose_eq_zero hVU, hQV, ← hsub Q (P * X)]
  ring

end Matrix
