/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Analysis.Matrix.SchurComplement
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Conditional multivariate Gaussian distributions

This file constructs the Gaussian kernel obtained by conditioning one block of a jointly
Gaussian vector on the other. For every positive-semidefinite joint covariance, the conditional
mean uses the observed covariance's Moore–Penrose inverse, and the conditional covariance is the
generalized Schur complement. The formula defines the kernel at every observed value, including
outside the affine support; it agrees almost everywhere with the regular conditional distribution.
A positive-definite observed block recovers the ordinary inverse formula.

## Main definitions

* `EuclideanSpace.gaussianCondMean` — the affine conditional mean;
* `Matrix.gaussianCondCov` — the conditional covariance, as a generalized (pseudoinverse)
  Schur complement;
* `EuclideanSpace.gaussianCondKernel` — the corresponding Markov kernel.

## Main results

* `TauCeti.Probability.condDistrib_multivariateGaussian` — the conditional-distribution formula.
* `TauCeti.Probability.condDistrib_sumEquivProd_of_hasLaw_dirac` — the point-mass conditional
  law of a vector whose law is a point mass.
* `EuclideanSpace.map_snd_fst_multivariateGaussian` — the joint-law factorization into the
  observed marginal and conditional kernel.
* `ProbabilityTheory.HasLaw.indepFun_gaussianResidual` — independence of the centered
  regression residual and the observed block.
* `EuclideanSpace.gaussianCondKernel_of_submatrix_eq_zero` — the unconditional first-block
  Gaussian law when the observed covariance block is zero.
* `EuclideanSpace.gaussianCondKernel_inv_smul` — scaling the joint covariance by `τ⁻¹` keeps
  the regression mean and scales the conditional covariance by `τ⁻¹`.
* `EuclideanSpace.gaussianCondMean_of_posDef` and `Matrix.gaussianCondCov_of_posDef` —
  the ordinary-inverse formulas for a positive-definite observed covariance block.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Matrix

namespace EuclideanSpace

variable {ι κ : Type*}

/-- The affine conditional-mean formula for the `ι`-block given the `κ`-block.
Its interpretation as a conditional-law parameter requires a positive-semidefinite joint
covariance, including a singular observed covariance block, as in
`TauCeti.Probability.condDistrib_multivariateGaussian`. -/
noncomputable def gaussianCondMean [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (x₂ : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ ι :=
  let m₁ := (EuclideanSpace.sumEquivProd m).1
  let m₂ := (EuclideanSpace.sumEquivProd m).2
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  m₁ + (S₁₂ * S₂₂.covariancePseudoInverse).toEuclideanLin (x₂ - m₂)

/-- The defining formula for the conditional Gaussian mean. -/
theorem gaussianCondMean_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (x₂ : EuclideanSpace ℝ κ) :
    gaussianCondMean m S x₂ =
      (EuclideanSpace.sumEquivProd m).1 +
        (S.submatrix Sum.inl Sum.inr *
          (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
          (x₂ - (EuclideanSpace.sumEquivProd m).2) :=
  (rfl)

/-- An invertible observed covariance recovers the ordinary regression formula. -/
theorem gaussianCondMean_of_posDef [Fintype ι] [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) (x₂ : EuclideanSpace ℝ κ) :
    m.gaussianCondMean S x₂ = (EuclideanSpace.sumEquivProd m).1 +
      (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
        (x₂ - (EuclideanSpace.sumEquivProd m).2) := by
  rw [gaussianCondMean_def, Matrix.covariancePseudoInverse_of_posDef hS₂₂]

end EuclideanSpace

namespace Matrix

variable {ι κ : Type*}

/-- The generalized Schur-complement formula for the conditional covariance of the `ι`-block.
Its interpretation as a conditional-law parameter requires a positive-semidefinite joint
covariance, including a singular observed covariance block, as in
`TauCeti.Probability.condDistrib_multivariateGaussian`. -/
noncomputable def gaussianCondCov [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix ι ι ℝ :=
  S.submatrix Sum.inl Sum.inl -
    S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
      S.submatrix Sum.inr Sum.inl

/-- The defining formula for the conditional Gaussian covariance. -/
theorem gaussianCondCov_def [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    gaussianCondCov S =
      S.submatrix Sum.inl Sum.inl -
        S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse *
          S.submatrix Sum.inr Sum.inl :=
  (rfl)

/-- An invertible observed covariance recovers the ordinary Schur complement. -/
theorem gaussianCondCov_of_posDef [Fintype κ] [DecidableEq κ]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) :
    S.gaussianCondCov = S.submatrix Sum.inl Sum.inl -
      S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
        S.submatrix Sum.inr Sum.inl := by
  rw [gaussianCondCov_def, covariancePseudoInverse_of_posDef hS₂₂]

end Matrix

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The conditional covariance of a positive-semidefinite block matrix is positive semidefinite,
including when the observed block is singular. -/
theorem Matrix.PosSemidef.gaussianCondCov {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS : S.PosSemidef) : (S.gaussianCondCov).PosSemidef := by
  have hS₂₁ : S.submatrix Sum.inr Sum.inl = (S.submatrix Sum.inl Sum.inr)ᴴ := by
    ext i j
    exact (hS.isHermitian.apply _ _).symm
  have hblocks : Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inl Sum.inr)ᴴ (S.submatrix Sum.inr Sum.inr) = S := by
    rw [← hS₂₁]
    simpa only [Matrix.toBlocks₁₁_eq_submatrix, Matrix.toBlocks₁₂_eq_submatrix,
      Matrix.toBlocks₂₁_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix] using
      Matrix.fromBlocks_toBlocks S
  rw [Matrix.gaussianCondCov_def, hS₂₁]
  exact (hblocks ▸ hS).schur_complement₂₂_covariancePseudoInverse

/-- The conditional covariance of a positive-definite block matrix is positive definite. -/
theorem Matrix.PosDef.gaussianCondCov [Finite ι] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS : S.PosDef) :
    (S.gaussianCondCov).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := hS.submatrix Sum.inr_injective
  let _ := hS₂₂.isUnit.invertible
  have hS₂₁ : S₂₁ = Matrix.conjTranspose S₁₂ := by
    ext i j
    simpa [S₂₁, S₁₂, Matrix.conjTranspose_apply] using
      (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  have hblocks' : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by
    ext (i | i) (j | j) <;> rfl
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ (Matrix.conjTranspose S₁₂) S₂₂ = S := by
    rw [← hS₂₁]
    exact hblocks'
  have hpos : (S₁₁ - S₁₂ * S₂₂⁻¹ * Matrix.conjTranspose S₁₂).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ S₁₁ S₁₂ hS₂₂).mp (hblocks ▸ hS.posSemidef)
  let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks S₁₁ S₁₂ (Matrix.conjTranspose S₁₂) S₂₂) :=
    Invertible.copy ‹Invertible S› _ hblocks
  let _ : Invertible (S₁₁ - S₁₂ * ⅟S₂₂ * Matrix.conjTranspose S₁₂) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible S₁₁ S₁₂ (Matrix.conjTranspose S₁₂) S₂₂
  have hunit : IsUnit (S₁₁ - S₁₂ * S₂₂⁻¹ * Matrix.conjTranspose S₁₂) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      (isUnit_of_invertible (S₁₁ - S₁₂ * ⅟S₂₂ * Matrix.conjTranspose S₁₂))
  rw [Matrix.gaussianCondCov_def, Matrix.covariancePseudoInverse_of_posDef hS₂₂]
  -- Expose the named block matrices so the Schur-complement theorem applies directly.
  change (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁).PosDef
  rw [hS₂₁]
  exact hpos.posDef_iff_isUnit.mpr hunit

namespace EuclideanSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The Gaussian Markov kernel given by the conditional-law formula.
`TauCeti.Probability.condDistrib_multivariateGaussian` identifies it with the conditional
distribution when the joint covariance is positive semidefinite. The formula specifies the kernel
on the entire observed space, even outside the affine support. -/
noncomputable def gaussianCondKernel (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) where
  toFun x₂ := multivariateGaussian (m.gaussianCondMean S x₂) S.gaussianCondCov
  measurable' := by
    have hparameters : Measurable fun x₂ => (m.gaussianCondMean S x₂, S.gaussianCondCov) := by
      apply Measurable.prodMk
      · rw [funext fun x₂ => m.gaussianCondMean_def S x₂]
        fun_prop
      · exact measurable_const
    -- Present the kernel family as the uncurried measurable Gaussian parameter map.
    change Measurable
      (Function.uncurry multivariateGaussian ∘ fun x₂ =>
        (m.gaussianCondMean S x₂, S.gaussianCondCov))
    exact measurable_multivariateGaussian.comp hparameters

/-- The conditional Gaussian kernel evaluates to the Gaussian law with the displayed conditional
mean and covariance. -/
@[simp]
theorem gaussianCondKernel_apply (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (x₂ : EuclideanSpace ℝ κ) :
    gaussianCondKernel m S x₂ =
      multivariateGaussian (m.gaussianCondMean S x₂) S.gaussianCondCov :=
  (rfl)

/-- At a zero observed block the kernel returns the Gaussian law of the first block at every
observed value. For a valid joint covariance this is the unconditional first marginal. -/
@[simp 1100]
theorem gaussianCondKernel_of_submatrix_eq_zero (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS₂₂ : S.submatrix Sum.inr Sum.inr = 0)
    (x₂ : EuclideanSpace ℝ κ) :
    m.gaussianCondKernel S x₂ =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).1 (S.submatrix Sum.inl Sum.inl) := by
  simp [gaussianCondKernel_apply, gaussianCondMean_def, Matrix.gaussianCondCov_def, hS₂₂]

/-- Scaling the joint covariance by `τ⁻¹` leaves the Gaussian regression mean unchanged and
scales the conditional covariance by `τ⁻¹`. -/
theorem gaussianCondKernel_inv_smul (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} {τ : ℝ} (hτ : 0 < τ) (x₂ : EuclideanSpace ℝ κ) :
    m.gaussianCondKernel (τ⁻¹ • S) x₂ =
      multivariateGaussian (m.gaussianCondMean S x₂) (τ⁻¹ • S.gaussianCondCov) := by
  rw [gaussianCondKernel_apply, gaussianCondMean_def, gaussianCondMean_def,
    Matrix.gaussianCondCov_def, Matrix.gaussianCondCov_def]
  simp only [Matrix.submatrix_smul, Pi.smul_apply,
    Matrix.covariancePseudoInverse_smul _ (inv_pos.mpr hτ).le, inv_inv]
  congr 2
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, mul_inv_cancel₀ hτ.ne',
      mul_one]

instance isMarkovKernel_gaussianCondKernel (m : EuclideanSpace ℝ (ι ⊕ κ))
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : IsMarkovKernel (gaussianCondKernel m S) where
  isProbabilityMeasure x := by
    rw [gaussianCondKernel_apply]
    infer_instance

end EuclideanSpace

namespace TauCeti.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private noncomputable def gaussianRegressionMatrix
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix ι κ ℝ :=
  S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse

private noncomputable def gaussianResidualMatrix
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : Matrix ι (ι ⊕ κ) ℝ :=
  Matrix.fromCols 1 (-gaussianRegressionMatrix S)

private noncomputable def gaussianSndMatrix : Matrix κ (ι ⊕ κ) ℝ :=
  Matrix.fromCols 0 1

omit [Fintype ι] [DecidableEq ι] in
private theorem gaussianRegressionMatrix_mul_block22
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    gaussianRegressionMatrix S * S.submatrix Sum.inr Sum.inr = S.submatrix Sum.inl Sum.inr := by
  simpa only [gaussianRegressionMatrix, Matrix.toBlocks₁₂_eq_submatrix,
    Matrix.toBlocks₂₂_eq_submatrix] using hS.toBlocks₁₂_mul_covariancePseudoInverse_mul

private theorem gaussianSndMatrix_mulVec (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (gaussianSndMatrix (ι := ι) (κ := κ)).toEuclideanLin x =
      (EuclideanSpace.sumEquivProd x).2 := by
  ext i
  have happly : ((gaussianSndMatrix (ι := ι) (κ := κ)).toEuclideanLin x).ofLp =
      Matrix.mulVec (gaussianSndMatrix (ι := ι) (κ := κ)) x.ofLp := by
    simpa only [Matrix.mulVecLin_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (gaussianSndMatrix (ι := ι) (κ := κ)) x
  -- Compare coordinates through the underlying unweighted function representation.
  change ((gaussianSndMatrix (ι := ι) (κ := κ)).toEuclideanLin x).ofLp i = _
  rw [happly, gaussianSndMatrix, Matrix.fromCols_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  rfl

private theorem gaussianResidualMatrix_mulVec (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (gaussianResidualMatrix S).toEuclideanLin x =
      (EuclideanSpace.sumEquivProd x).1 -
        (gaussianRegressionMatrix S).toEuclideanLin (EuclideanSpace.sumEquivProd x).2 := by
  ext i
  have hleft : ((gaussianResidualMatrix S).toEuclideanLin x).ofLp =
      Matrix.mulVec (gaussianResidualMatrix S) x.ofLp := by
    simpa only [Matrix.mulVecLin_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (gaussianResidualMatrix S) x
  have hright : ((gaussianRegressionMatrix S).toEuclideanLin
      (EuclideanSpace.sumEquivProd x).2).ofLp =
      Matrix.mulVec (gaussianRegressionMatrix S) ((EuclideanSpace.sumEquivProd x).2).ofLp := by
    simpa only [Matrix.mulVecLin_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (gaussianRegressionMatrix S)
        (EuclideanSpace.sumEquivProd x).2
  -- Compare coordinates through the underlying unweighted function representation.
  change ((gaussianResidualMatrix S).toEuclideanLin x).ofLp i = _
  rw [hleft, WithLp.ofLp_sub, hright, gaussianResidualMatrix, Matrix.fromCols_mulVec]
  simp only [Matrix.one_mulVec, Matrix.neg_mulVec, Pi.sub_apply]
  rfl

private theorem gaussianResidualMatrix_mul_cov_mul_transpose
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    gaussianResidualMatrix S * S * (gaussianResidualMatrix S).transpose = S.gaussianCondCov := by
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  let A := gaussianRegressionMatrix S
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by
    ext (i | i) (j | j) <;> rfl
  have hAS₂₂ : A * S₂₂ = S₁₂ := gaussianRegressionMatrix_mul_block22 hS
  -- Unfold the residual map to expose multiplication of partitioned matrices.
  change Matrix.fromCols 1 (-A) * S * (Matrix.fromCols 1 (-A)).transpose = S.gaussianCondCov
  calc
    _ = Matrix.fromCols 1 (-A) * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
        (Matrix.fromCols 1 (-A)).transpose := by rw [← hblocks]
    _ = (S₁₁ - A * S₂₁) * 1 + (S₁₂ - A * S₂₂) * (-A).transpose := by
      simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
    _ = S₁₁ - A * S₂₁ := by
      rw [hAS₂₂, sub_self]
      simp only [Matrix.mul_one, Matrix.zero_mul, add_zero]
    _ = S.gaussianCondCov := by
      simp [Matrix.gaussianCondCov_def, S₁₁, S₂₁, A, gaussianRegressionMatrix,
        Matrix.mul_assoc]

private theorem gaussianResidualMatrix_mul_cov_mul_snd_transpose
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    gaussianResidualMatrix S * S *
      (gaussianSndMatrix (ι := ι) (κ := κ)).transpose = (0 : Matrix ι κ ℝ) := by
  let S₁₁ := S.submatrix Sum.inl Sum.inl
  let S₁₂ := S.submatrix Sum.inl Sum.inr
  let S₂₁ := S.submatrix Sum.inr Sum.inl
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  let A := gaussianRegressionMatrix S
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by
    ext (i | i) (j | j) <;> rfl
  have hAS₂₂ : A * S₂₂ = S₁₂ := gaussianRegressionMatrix_mul_block22 hS
  -- Unfold the two linear maps to expose multiplication of partitioned matrices.
  change Matrix.fromCols 1 (-A) * S *
    (Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ)).transpose =
      (0 : Matrix ι κ ℝ)
  calc
    _ = Matrix.fromCols 1 (-A) * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
        (Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ)).transpose := by
      rw [← hblocks]
    _ = (S₁₁ - A * S₂₁) * (0 : Matrix ι κ ℝ) +
        (S₁₂ - A * S₂₂) * (1 : Matrix κ κ ℝ) := by
      simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
        Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
    _ = (0 : Matrix ι κ ℝ) := by rw [hAS₂₂, sub_self]; simp

private theorem gaussianResidual_hasLaw {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (hS : S.PosSemidef) :
    HasLaw (fun x => (gaussianResidualMatrix S).toEuclideanLin x)
      (multivariateGaussian ((gaussianResidualMatrix S).toEuclideanLin m) S.gaussianCondCov)
      (multivariateGaussian m S) := by
  have h := HasLaw.comp
    (Y := fun x => (gaussianResidualMatrix S).toEuclideanLin x + 0)
    ⟨by fun_prop, map_affine_multivariateGaussian m hS (gaussianResidualMatrix S) 0⟩
    HasLaw.id
  rw [gaussianResidualMatrix_mul_cov_mul_transpose hS] at h
  simpa only [Function.comp_id, add_zero] using h

private theorem gaussianSnd_hasLaw {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (hS : S.PosSemidef) :
    HasLaw (fun x => (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian (EuclideanSpace.sumEquivProd m).2
        (S.submatrix Sum.inr Sum.inr)) (multivariateGaussian m S) := by
  let L : Matrix κ (ι ⊕ κ) ℝ := gaussianSndMatrix
  have hL (x : EuclideanSpace ℝ (ι ⊕ κ)) :
      L.toEuclideanLin x = (EuclideanSpace.sumEquivProd x).2 :=
    gaussianSndMatrix_mulVec x
  have hcov : L * S * L.transpose = S.submatrix Sum.inr Sum.inr := by
    let S₁₁ := S.submatrix Sum.inl Sum.inl
    let S₁₂ := S.submatrix Sum.inl Sum.inr
    let S₂₁ := S.submatrix Sum.inr Sum.inl
    let S₂₂ := S.submatrix Sum.inr Sum.inr
    have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by
      ext (i | i) (j | j) <;> rfl
    -- Unfold the second projection to expose multiplication of partitioned matrices.
    change Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ) * S *
      (Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ)).transpose = S₂₂
    calc
      _ = Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ) *
          Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ *
          (Matrix.fromCols (0 : Matrix κ ι ℝ) (1 : Matrix κ κ ℝ)).transpose := by
        rw [← hblocks]
      _ = S₂₂ := by
        simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows]
  have h := HasLaw.comp
    ⟨by fun_prop, map_affine_multivariateGaussian m hS L 0⟩ HasLaw.id
  rw [hcov] at h
  simpa only [hL, add_zero, Function.comp_id] using h

private theorem indepFun_gaussianSnd_gaussianResidual {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (hS : S.PosSemidef) :
    IndepFun (fun x => (EuclideanSpace.sumEquivProd x).2)
      (fun x => (gaussianResidualMatrix S).toEuclideanLin x) (multivariateGaussian m S) := by
  let X₂ := fun x : EuclideanSpace ℝ (ι ⊕ κ) => (EuclideanSpace.sumEquivProd x).2
  let R := fun x : EuclideanSpace ℝ (ι ⊕ κ) => (gaussianResidualMatrix S).toEuclideanLin x
  have hXR : HasGaussianLaw (fun x => (X₂ x, R x)) (multivariateGaussian m S) := by
    let T : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ]
        EuclideanSpace ℝ κ × EuclideanSpace ℝ ι :=
      (gaussianSndMatrix (ι := ι) (κ := κ)).toEuclideanLin.toContinuousLinearMap.prod
        (gaussianResidualMatrix S).toEuclideanLin.toContinuousLinearMap
    refine ⟨by fun_prop, ?_⟩
    have hgaussian : IsGaussian ((multivariateGaussian m S).map T) :=
      isGaussian_map_of_measurable (by fun_prop)
    have hfun : (fun x => (X₂ x, R x)) = T := by
      funext x
      simp only [T, X₂, R, ContinuousLinearMap.prod_apply,
        LinearMap.coe_toContinuousLinearMap']
      rw [gaussianSndMatrix_mulVec]
    rwa [hfun]
  refine hXR.indepFun_of_covariance_inner fun x₂ r => ?_
  rw [covariance_comm]
  simp only [R, X₂]
  have hsnd : (fun z => ⟪x₂, (EuclideanSpace.sumEquivProd z).2⟫) =
      fun z => ⟪x₂, (gaussianSndMatrix (ι := ι) (κ := κ)).toEuclideanLin z⟫ := by
    funext z
    rw [gaussianSndMatrix_mulVec]
  rw [hsnd]
  rw [covariance_inner_matrix_multivariateGaussian m hS,
    gaussianResidualMatrix_mul_cov_mul_snd_transpose hS]
  simp

private theorem gaussianCondKernel_eq_map_residual {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (hS : S.PosSemidef)
    (x₂ : EuclideanSpace ℝ κ) :
    m.gaussianCondKernel S x₂ =
      (multivariateGaussian ((gaussianResidualMatrix S).toEuclideanLin m) S.gaussianCondCov).map
        (fun r => r + (gaussianRegressionMatrix S).toEuclideanLin x₂) := by
  rw [EuclideanSpace.gaussianCondKernel_apply]
  symm
  have hfun : (fun r : EuclideanSpace ℝ ι =>
      r + (gaussianRegressionMatrix S).toEuclideanLin x₂) =
      fun r => (1 : Matrix ι ι ℝ).toEuclideanLin r +
        (gaussianRegressionMatrix S).toEuclideanLin x₂ := by
    funext r
    simp
  rw [hfun]
  rw [map_affine_multivariateGaussian _ (Matrix.PosSemidef.gaussianCondCov hS) 1]
  congr 1
  · rw [EuclideanSpace.gaussianCondMean_def, gaussianResidualMatrix_mulVec]
    simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq]
    rw [map_sub]
    simp only [gaussianRegressionMatrix]
    abel
  · simp

private theorem compProd_gaussianCondKernel_eq_map_prod {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (hS : S.PosSemidef) :
    multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr) ⊗ₘ
        m.gaussianCondKernel S =
      ((multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr)).prod
          (multivariateGaussian ((gaussianResidualMatrix S).toEuclideanLin m)
            S.gaussianCondCov)).map
        (fun z => (z.1, z.2 + (gaussianRegressionMatrix S).toEuclideanLin z.1)) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop))]
  congr with x₂
  rw [gaussianCondKernel_eq_map_residual m hS x₂,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- The joint Gaussian law factors into its observed marginal and the pseudoinverse
conditional kernel. The joint coordinates are ordered as observed, then retained. -/
theorem _root_.EuclideanSpace.map_snd_fst_multivariateGaussian
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian m S).map
        (fun x => ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr) ⊗ₘ
        m.gaussianCondKernel S := by
  have hprod := (indepFun_gaussianSnd_gaussianResidual m hS).hasLaw_prod
    (gaussianSnd_hasLaw m hS) (gaussianResidual_hasLaw m hS)
  rw [compProd_gaussianCondKernel_eq_map_prod m hS, ← hprod.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, gaussianResidualMatrix_mulVec]
  ext <;> simp

/-- The centered regression residual of a jointly Gaussian vector is independent of its
observed block, even when that block has singular covariance. If `S` is not positive
semidefinite the law is a Dirac mass and both functions are almost surely constant. -/
theorem _root_.ProbabilityTheory.HasLaw.indepFun_gaussianResidual {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {m : EuclideanSpace ℝ (ι ⊕ κ)} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) :
    IndepFun
      (fun ω => (EuclideanSpace.sumEquivProd (X ω)).1 - (EuclideanSpace.sumEquivProd m).1 -
        (S.submatrix Sum.inl Sum.inr *
          (S.submatrix Sum.inr Sum.inr).covariancePseudoInverse).toEuclideanLin
            ((EuclideanSpace.sumEquivProd (X ω)).2 - (EuclideanSpace.sumEquivProd m).2))
      (fun ω => (EuclideanSpace.sumEquivProd (X ω)).2) P := by
  by_cases hS : S.PosSemidef
  · let : IsProbabilityMeasure P := hX.isProbabilityMeasure
    have hprod := ((indepFun_gaussianSnd_gaussianResidual m hS).hasLaw_prod
      (gaussianSnd_hasLaw m hS) (gaussianResidual_hasLaw m hS)).comp hX
    have hindep := (indepFun_iff_hasLaw_prodMk_prod
      ((gaussianSnd_hasLaw m hS).comp hX) ((gaussianResidual_hasLaw m hS).comp hX)).mpr hprod
    have hcenter := hindep.symm.comp
      (φ := fun r => r - (gaussianResidualMatrix S).toEuclideanLin m) (ψ := id)
      (by fun_prop) measurable_id
    convert hcenter using 1
    · funext ω
      simp only [Function.comp_apply, gaussianResidualMatrix_mulVec, gaussianRegressionMatrix,
        map_sub]
      abel
    · rfl
  · have hP : IsProbabilityMeasure P := by
      rw [multivariateGaussian_of_not_posSemidef m hS] at hX
      exact hX.isProbabilityMeasure
    rw [multivariateGaussian_of_not_posSemidef m hS] at hX
    have hae := hX.ae_eq_of_dirac
    refine (indepFun_const_left (μ := P) (0 : EuclideanSpace ℝ ι) _).congr ?_
      Filter.EventuallyEq.rfl
    filter_upwards [hae] with ω hω
    simp [hω]

omit [DecidableEq ι] [DecidableEq κ] in
/-- If a vector has the point-mass law at `m`, then almost every observation of its second block
is the second block of `m`, and the regular conditional law of the first block given it is the
point mass at the first block of `m`. This is the conditioning of a Gaussian vector whose
totalized law is a point mass, as for a covariance that is zero or not positive semidefinite. -/
theorem condDistrib_sumEquivProd_of_hasLaw_dirac {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ (ι ⊕ κ))
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (hX : HasLaw X (Measure.dirac m) P) :
    ∀ᵐ x₂ ∂P.map fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2,
      x₂ = (EuclideanSpace.sumEquivProd m).2 ∧
        condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
            (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P x₂ =
          Measure.dirac (EuclideanSpace.sumEquivProd m).1 := by
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1) =ᵐ[P]
      fun _ ↦ (EuclideanSpace.sumEquivProd m).1 :=
    hX.ae_eq_of_dirac.fun_comp fun x ↦ (EuclideanSpace.sumEquivProd x).1
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) =ᵐ[P]
      fun _ ↦ (EuclideanSpace.sumEquivProd m).2 :=
    hX.ae_eq_of_dirac.fun_comp fun x ↦ (EuclideanSpace.sumEquivProd x).2
  have hobs : ∀ᵐ x₂ ∂P.map fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2,
      x₂ = (EuclideanSpace.sumEquivProd m).2 :=
    (ae_map_iff (by fun_prop) (measurableSet_singleton _)).mpr hsnd
  rw [condDistrib_congr_left hfst]
  filter_upwards [condDistrib_const (by fun_prop) (EuclideanSpace.sumEquivProd m).1, hobs]
    with x₂ hx₂ hm
  exact ⟨hm, by rw [hx₂, Kernel.deterministic_apply]⟩

/-- For a jointly Gaussian vector with positive-semidefinite covariance, the regular conditional
law of the first block given the second is Gaussian with the generalized Schur complement and
pseudoinverse regression mean. Singular observed blocks and Dirac conditional laws are included. -/
theorem condDistrib_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ (ι ⊕ κ))
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) :
    condDistrib (fun ω => (EuclideanSpace.sumEquivProd (X ω)).1)
        (fun ω => (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
      P.map (fun ω => (EuclideanSpace.sumEquivProd (X ω)).2)] m.gaussianCondKernel S := by
  let : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let X₂ := fun ω => (EuclideanSpace.sumEquivProd (X ω)).2
  have hX₂ := (gaussianSnd_hasLaw m hS).comp hX
  refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop) ?_
  have hX₂map : P.map X₂ =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2
        (S.submatrix Sum.inr Sum.inr) := by
    -- Match the compositional form used by `HasLaw.map_eq`.
    change P.map ((fun x => (EuclideanSpace.sumEquivProd x).2) ∘ X) = _
    exact hX₂.map_eq
  rw [hX₂map, ← m.map_snd_fst_multivariateGaussian hS, ← hX.map_eq,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]
  rfl

end TauCeti.Probability
