/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Gaussian conditioning through the precision matrix

When the joint covariance of a Gaussian vector indexed by `ι ⊕ κ` is the inverse of a positive
definite precision matrix `Q`, conditioning the `ι`-block on the `κ`-block reads off the blocks of
`Q` directly, with no Schur complement: the conditional covariance is `(Q_{ιι})⁻¹`, and the
conditional mean is `m_ι - (Q_{ιι})⁻¹ Q_{ικ} (x_κ - m_κ)`. These are the block-inverse identities
behind the canonical parametrization of Gaussian Markov random fields, whose conditional laws are
read off the sparse precision matrix.

## Main results

* `Matrix.gaussianCondCov_inv` — the Schur complement of `Q⁻¹` is `(Q.toBlocks₁₁)⁻¹`;
* `EuclideanSpace.gaussianCondMean_inv` — the regression mean in terms of the blocks of `Q`;
* `EuclideanSpace.gaussianCondKernel_inv` — the conditional Gaussian kernel at the covariance
  `Q⁻¹`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.5 and (2.15), p. 26.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace Matrix

variable {Q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}

/-- The two blocks of `Q * Q⁻¹ = 1` in the first block row. -/
private theorem PosDef.toBlocks_mul_inv (hQ : Q.PosDef) :
    Q.toBlocks₁₁ * Q⁻¹.toBlocks₁₁ + Q.toBlocks₁₂ * Q⁻¹.toBlocks₂₁ = 1 ∧
      Q.toBlocks₁₁ * Q⁻¹.toBlocks₁₂ + Q.toBlocks₁₂ * Q⁻¹.toBlocks₂₂ = 0 := by
  have h := Q.mul_nonsing_inv hQ.det_pos.ne'.isUnit
  constructor
  · rw [← toBlocks₁₁_mul, h, toBlocks₁₁_one]
  · rw [← toBlocks₁₂_mul, h, toBlocks₁₂_one]

/-- The regression coefficient `S_{ικ} S_{κκ}⁻¹` of the covariance `S = Q⁻¹` is
`-(Q_{ιι})⁻¹ Q_{ικ}`. -/
private theorem PosDef.inv_toBlocks₁₂_mul_inv (hQ : Q.PosDef) :
    Q⁻¹.toBlocks₁₂ * (Q⁻¹.toBlocks₂₂)⁻¹ = -((Q.toBlocks₁₁)⁻¹ * Q.toBlocks₁₂) := by
  have hQ₁₁ : IsUnit Q.toBlocks₁₁.det :=
    (hQ.submatrix Sum.inl_injective).det_pos.ne'.isUnit
  have hS₂₂ : IsUnit Q⁻¹.toBlocks₂₂.det :=
    (hQ.inv.submatrix Sum.inr_injective).det_pos.ne'.isUnit
  have h := (PosDef.toBlocks_mul_inv hQ).2
  rw [add_eq_zero_iff_eq_neg] at h
  calc Q⁻¹.toBlocks₁₂ * (Q⁻¹.toBlocks₂₂)⁻¹
      = (Q.toBlocks₁₁)⁻¹ * (Q.toBlocks₁₁ * Q⁻¹.toBlocks₁₂) * (Q⁻¹.toBlocks₂₂)⁻¹ := by
        rw [← Matrix.mul_assoc (Q.toBlocks₁₁)⁻¹, nonsing_inv_mul _ hQ₁₁, Matrix.one_mul]
    _ = -((Q.toBlocks₁₁)⁻¹ * Q.toBlocks₁₂) := by
        rw [h, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          mul_nonsing_inv _ hS₂₂, Matrix.mul_one]

/-- **The conditional covariance at an inverse precision.** For a positive definite `Q`, the
Schur complement of the covariance `Q⁻¹` along its `κ`-block is `(Q_{ιι})⁻¹`. -/
theorem gaussianCondCov_inv (hQ : Q.PosDef) :
    (Q⁻¹).gaussianCondCov = (Q.toBlocks₁₁)⁻¹ := by
  have hQ₁₁ : IsUnit Q.toBlocks₁₁.det :=
    (hQ.submatrix Sum.inl_injective).det_pos.ne'.isUnit
  rw [gaussianCondCov_of_posDef (hQ.inv.submatrix Sum.inr_injective), ← toBlocks₁₁_eq_submatrix,
    ← toBlocks₁₂_eq_submatrix, ← toBlocks₂₂_eq_submatrix, ← toBlocks₂₁_eq_submatrix,
    PosDef.inv_toBlocks₁₂_mul_inv hQ, Matrix.neg_mul, sub_neg_eq_add]
  calc Q⁻¹.toBlocks₁₁ + (Q.toBlocks₁₁)⁻¹ * Q.toBlocks₁₂ * Q⁻¹.toBlocks₂₁
      = (Q.toBlocks₁₁)⁻¹ * (Q.toBlocks₁₁ * Q⁻¹.toBlocks₁₁ + Q.toBlocks₁₂ * Q⁻¹.toBlocks₂₁) := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, nonsing_inv_mul _ hQ₁₁, Matrix.one_mul,
          Matrix.mul_assoc]
    _ = (Q.toBlocks₁₁)⁻¹ := by rw [(PosDef.toBlocks_mul_inv hQ).1, Matrix.mul_one]

end Matrix

namespace EuclideanSpace

variable {Q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}

/-- **The conditional mean at an inverse precision.** For a positive definite `Q`, the regression
mean of the `ι`-block given the `κ`-block under the covariance `Q⁻¹` is
`m_ι - (Q_{ιι})⁻¹ Q_{ικ} (x_κ - m_κ)`. -/
theorem gaussianCondMean_inv (m : EuclideanSpace ℝ (ι ⊕ κ)) (hQ : Q.PosDef)
    (x₂ : EuclideanSpace ℝ κ) :
    m.gaussianCondMean Q⁻¹ x₂ = (EuclideanSpace.sumEquivProd m).1 -
      ((Q.toBlocks₁₁)⁻¹ * Q.toBlocks₁₂).toEuclideanLin
        (x₂ - (EuclideanSpace.sumEquivProd m).2) := by
  rw [gaussianCondMean_of_posDef m (hQ.inv.submatrix Sum.inr_injective),
    ← Matrix.toBlocks₁₂_eq_submatrix, ← Matrix.toBlocks₂₂_eq_submatrix,
    Matrix.PosDef.inv_toBlocks₁₂_mul_inv hQ, map_neg, LinearMap.neg_apply, ← sub_eq_add_neg]

/-- **The conditional Gaussian kernel at an inverse precision.** For a positive definite `Q`, the
conditional law of the `ι`-block given `x₂` under `N(m, Q⁻¹)` is
`N(m_ι - (Q_{ιι})⁻¹ Q_{ικ} (x₂ - m_κ), (Q_{ιι})⁻¹)`. -/
theorem gaussianCondKernel_inv (m : EuclideanSpace ℝ (ι ⊕ κ)) (hQ : Q.PosDef)
    (x₂ : EuclideanSpace ℝ κ) :
    m.gaussianCondKernel Q⁻¹ x₂ = multivariateGaussian
      ((EuclideanSpace.sumEquivProd m).1 -
        ((Q.toBlocks₁₁)⁻¹ * Q.toBlocks₁₂).toEuclideanLin (x₂ - (EuclideanSpace.sumEquivProd m).2))
      (Q.toBlocks₁₁)⁻¹ := by
  rw [gaussianCondKernel_apply, gaussianCondMean_inv m hQ, Matrix.gaussianCondCov_inv hQ]

end EuclideanSpace
