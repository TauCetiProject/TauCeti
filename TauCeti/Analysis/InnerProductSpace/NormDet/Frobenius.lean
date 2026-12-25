/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.MeanInequalities

/-!
# A Frobenius bound for the norm determinant

For a real or complex linear map `A` with source of finite dimension `d` and arbitrary target,
`LinearMap.normDet_le_frobenius_div_sqrt_pow` bounds the norm determinant by `(‖A‖_F / √d)ᵈ`,
where `‖A‖_F` is the Frobenius norm. If `d = 0`, both sides equal one.

Over `ℝ`, `A.normDet` is the factor by which `A` scales `d`-dimensional volume. Over `ℂ`,
it is the norm of the induced map on the `d`th complex exterior power. The factor for
`2d`-dimensional real volume is then `A.normDet ^ 2`.

For a square matrix `A` of size `n`, `Matrix.norm_det_le_frobenius_norm_div_sqrt_pow` reads this as
`‖det A‖ ≤ (‖A‖_F / √n)ⁿ` for the scoped Frobenius norm, that is
`√n * ‖det A‖ ^ (1 / n) ≤ ‖A‖_F` for `n ≥ 1`.
-/

public section

open Module TauCeti.UnitarilyInvariantSeminorm

/-- For a map with source of dimension `d`, the norm determinant is at most `(‖A‖_F / √d)ᵈ`.
Apply Hadamard's inequality to an orthonormal basis and bound the geometric mean of the
lengths of its images by their root mean square. -/
theorem LinearMap.normDet_le_frobenius_div_sqrt_pow {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (A : E →ₗ[𝕜] F) :
    A.normDet ≤ (TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F A /
      √(finrank 𝕜 E : ℝ)) ^ finrank 𝕜 E := by
  let b := stdOrthonormalBasis 𝕜 E
  refine (A.normDet_le_prod_norm b).trans ?_
  rw [frobenius_apply b]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Real.prod_le_sqrt_sum_sq_div_sqrt_card_pow Finset.univ (fun i ↦ ‖A (b i)‖)
      (fun i _ ↦ norm_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- For a square matrix of size `n`, the norm of the determinant is at most `(‖A‖_F / √n) ^ n`,
where `‖A‖_F` is the Frobenius norm: the geometric mean of the singular values is at most their
root mean square. If `n = 0`, both sides equal one. -/
theorem Matrix.norm_det_le_frobenius_norm_div_sqrt_pow {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) :
    ‖A.det‖ ≤ (‖A‖ / √(Fintype.card n : ℝ)) ^ Fintype.card n := by
  have h := (Matrix.toEuclideanLin A).normDet_le_frobenius_div_sqrt_pow
  rwa [Matrix.frobenius_toEuclideanLin, finrank_euclideanSpace, LinearMap.normDet_eq_norm_det,
    LinearMap.det_toLpLin] at h
