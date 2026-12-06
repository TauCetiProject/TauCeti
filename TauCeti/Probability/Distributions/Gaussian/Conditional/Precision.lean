/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.SchurComplement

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

/-- **The conditional covariance at an inverse precision.** For a positive definite `Q`, the
Schur complement of the covariance `Q⁻¹` along its `κ`-block is `(Q_{ιι})⁻¹`. -/
theorem gaussianCondCov_inv (hQ : Q.PosDef) :
    (Q⁻¹).gaussianCondCov = (Q.toBlocks₁₁)⁻¹ := by
  have h := inv_toBlocks₁₁_nonsing_inv hQ.inv.det_pos.ne'.isUnit hQ.inv.isUnit_det_toBlocks₂₂
  rw [nonsing_inv_nonsing_inv _ hQ.det_pos.ne'.isUnit] at h
  rw [gaussianCondCov_of_posDef (hQ.inv.submatrix Sum.inr_injective), h]
  simp only [toBlocks₁₁_eq_submatrix, toBlocks₁₂_eq_submatrix, toBlocks₂₁_eq_submatrix,
    toBlocks₂₂_eq_submatrix]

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
  have h := Matrix.toBlocks₁₂_mul_inv_toBlocks₂₂ hQ.inv.det_pos.ne'.isUnit
    hQ.inv.isUnit_det_toBlocks₂₂
  rw [Matrix.nonsing_inv_nonsing_inv _ hQ.det_pos.ne'.isUnit] at h
  simp only [gaussianCondMean_of_posDef m (hQ.inv.submatrix Sum.inr_injective),
    ← Matrix.toBlocks₁₂_eq_submatrix, ← Matrix.toBlocks₂₂_eq_submatrix, h, map_neg,
    LinearMap.neg_apply, sub_eq_add_neg]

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
