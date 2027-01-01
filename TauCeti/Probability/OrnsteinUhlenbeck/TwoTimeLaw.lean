/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Mehler
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# The stationary Ornstein–Uhlenbeck two-time law

For `t ≥ 0`, starting the Ornstein–Uhlenbeck kernel in equilibrium gives a pair of standard
Gaussian vectors with cross-covariance `exp (-t) • 1`. The joint law lets one evaluate
two-time observables as integrals against a single multivariate Gaussian.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Schur complement of the stationary two-time covariance is the noise covariance. -/
private theorem one_sub_exp_neg_smul_one_mul_self (t : ℝ) :
    1 - Real.exp (-t) • (1 : Matrix ι ι ℝ) * Real.exp (-t) • (1 : Matrix ι ι ℝ) =
      (1 - Real.exp (-2 * t)) • (1 : Matrix ι ι ℝ) := by
  rw [← sq, sub_smul, one_smul]
  simp only [smul_pow, one_pow, Real.exp_neg_sq]

omit [Fintype ι] in
/-- For `t ≥ 0` the covariance matrix of the stationary law at times `0` and `t` is positive
semidefinite. -/
theorem posSemidef_fromBlocks_one_exp_neg_smul_one [Finite ι] {t : ℝ} (ht : 0 ≤ t) :
    (fromBlocks (1 : Matrix ι ι ℝ) (Real.exp (-t) • 1) (Real.exp (-t) • 1)
      (1 : Matrix ι ι ℝ)).PosSemidef := by
  cases nonempty_fintype ι
  have hB : (Real.exp (-t) • (1 : Matrix ι ι ℝ))ᴴ = Real.exp (-t) • 1 := by simp
  let : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have h := PosDef.fromBlocks₂₂ 1 (Real.exp (-t) • (1 : Matrix ι ι ℝ))
    (PosDef.one (n := ι) (R := ℝ))
  rw [hB, inv_one, Matrix.mul_one, one_sub_exp_neg_smul_one_mul_self] at h
  exact h.mpr (PosSemidef.one.smul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))))

-- We use `EuclideanSpace.map_snd_fst_multivariateGaussian` to condition on the second block.
-- The Schur complement gives the noise covariance, and reversibility puts the two blocks in
-- chronological order.
/-- The stationary joint law at times `0` and `t ≥ 0` is centred Gaussian with identity
diagonal blocks and off-diagonal blocks `exp (-t) • 1`. The equivalence `sumEquivProd`
splits the Gaussian vector into its two observations. This includes the singular case
`t = 0`, when the observations coincide. -/
theorem stdGaussian_compProd_ouKernel {t : ℝ} (ht : 0 ≤ t) :
    stdGaussian (EuclideanSpace ℝ ι) ⊗ₘ ouKernel t =
      (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (fromBlocks 1 (Real.exp (-t) • 1) (Real.exp (-t) • 1) 1)).map
          EuclideanSpace.sumEquivProd := by
  let B := Real.exp (-t) • (1 : Matrix ι ι ℝ)
  let S := fromBlocks 1 B B 1
  have hSchur : 1 - B * B = (1 - Real.exp (-2 * t)) • (1 : Matrix ι ι ℝ) :=
    one_sub_exp_neg_smul_one_mul_self t
  have hS : S.PosSemidef := posSemidef_fromBlocks_one_exp_neg_smul_one ht
  have h₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := by
    simp [S, ← toBlocks₂₂_eq_submatrix, PosDef.one]
  have hk : EuclideanSpace.gaussianCondKernel 0 S = ouKernel t := by
    ext x : 1
    rw [EuclideanSpace.gaussianCondKernel_apply, ouKernel_apply,
      EuclideanSpace.gaussianCondMean_of_posDef _ h₂₂, gaussianCondCov_of_posDef h₂₂]
    simp [S, ← toBlocks₁₁_eq_submatrix, ← toBlocks₁₂_eq_submatrix,
      ← toBlocks₂₁_eq_submatrix, ← toBlocks₂₂_eq_submatrix, hSchur]
    simp [B]
  have h := EuclideanSpace.map_snd_fst_multivariateGaussian 0 hS
  rw [hk, ← toBlocks₂₂_eq_submatrix, map_zero, Prod.snd_zero] at h
  simp only [S, toBlocks_fromBlocks₂₂, multivariateGaussian_zero_one] at h
  rw [← (isReversible_ouKernel ht).measurePreserving_swap.map_eq, ← h,
    Measure.map_map measurable_swap (by fun_prop)]
  simp only [Function.comp_def, Prod.swap_prod_mk, Prod.mk.eta, B]

end TauCeti.Probability
