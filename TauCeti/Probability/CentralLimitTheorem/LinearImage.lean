/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Linear images of the multivariate central limit theorem

Let `ξ 0, ξ 1, …` be independent, identically distributed, square-integrable random vectors in
`EuclideanSpace ℝ ι` with mean `m` and covariance matrix `S`, and let `M` be a real `κ × ι`
matrix. By the multivariate central limit theorem and the continuous mapping theorem, the
normalized images `t^(-1/2) M (ξ 0 + ⋯ + ξ (t - 1) - t m)` converge in law to the centred Gaussian
with covariance `M S Mᵀ`; when `M m = 0` the centring term vanishes. Combined with Slutsky's lemma
`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`, the same limit holds for every
family `Y t` that differs from these images by a term tending to `0` in probability: an
asymptotically linear family is asymptotically normal.

This is the step from asymptotic linearity to asymptotic normality in the Polyak–Ruppert theorem
for averaged stochastic approximation: there `Y t = √t (a t - x⋆)`, where `a t` is the average of
the first `t` iterates and `x⋆` the zero of the mean field, `ξ` is the noise, and `M = -A⁻¹` for the
Jacobian `A` of the mean field at `x⋆`.

## Main results

* `Matrix.tendstoInDistribution_inv_sqrt_smul_toEuclideanLin_sum_sub`: the normalized centred
  images `(√t)⁻¹ • M (∑_{i < t} ξ i - t • E[ξ 0])` converge in law to `N(0, M S Mᵀ)`.
* `Matrix.tendstoInDistribution_inv_sqrt_smul_toEuclideanLin_sum`: when `M` sends the mean of
  `ξ 0` to `0`, the normalized images `(√t)⁻¹ • M (∑_{i < t} ξ i)` converge in law to
  `N(0, M S Mᵀ)`.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Theorem 2.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, version 3 (2024),
  Appendix B, proof of Theorem B.1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti
open scoped Matrix

namespace Matrix

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ξ : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ κ}

/-- **Linear images in the multivariate central limit theorem.** Let `ξ 0, ξ 1, …` be independent,
identically distributed and square-integrable random vectors with covariance matrix
`S = covMatrix (P.map (ξ 0))`, and let `M` be a real matrix. Then the centred images
`(√t)⁻¹ • M (∑_{i < t} ξ i - t • E[ξ 0])` converge in law to any random vector `Z` with law
`multivariateGaussian 0 (M * S * Mᵀ)`. -/
theorem tendstoInDistribution_inv_sqrt_smul_toEuclideanLin_sum_sub (M : Matrix κ ι ℝ)
    (hindep : iIndepFun ξ P) (hident : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (M * covMatrix (P.map (ξ 0)) * Mᵀ)) P') :
    TendstoInDistribution
      (fun (t : ℕ) ω ↦
        (√(t : ℝ))⁻¹ • M.toEuclideanLin (∑ i ∈ range t, ξ i ω - (t : ℝ) • P[ξ 0]))
      atTop Z (fun _ ↦ P) P' := by
  have hS : (covMatrix (P.map (ξ 0))).PosSemidef := posSemidef_covMatrix_map hL2
  have hcov (i j : ι) : cov[(ξ 0 · i), (ξ 0 · j); P] = covMatrix (P.map (ξ 0)) i j := by
    rw [covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop)
      hL2.aestronglyMeasurable.aemeasurable]
  -- The central limit theorem, with the identity of the Gaussian space as limit, then the
  -- continuous linear map `M`, which commutes with the scaling.
  have hclt := (tendstoInDistribution_inv_sqrt_smul_sum_sub
    (HasLaw.id (μ := multivariateGaussian 0 (covMatrix (P.map (ξ 0))))) hcov hL2 hindep
    hident).continuous_comp M.toEuclideanLin.continuous_of_finiteDimensional
  have hfun : (fun (t : ℕ) ω ↦
      (√(t : ℝ))⁻¹ • M.toEuclideanLin (∑ i ∈ range t, ξ i ω - (t : ℝ) • P[ξ 0])) =
      fun (t : ℕ) ↦ M.toEuclideanLin ∘
        fun ω ↦ (√(t : ℝ))⁻¹ • (∑ i ∈ range t, ξ i ω - (t : ℝ) • P[ξ 0]) := by
    funext t ω
    simp only [Function.comp_apply, map_smul]
  rw [hfun]
  refine hclt.congr_map hclt.forall_aemeasurable hZ.aemeasurable (.of_forall fun _ ↦ rfl) ?_
  -- The law of the limit is the image of `N(0, S)` under `M`.
  rw [hZ.map_eq, Function.comp_id]
  simpa using TauCeti.Probability.map_affine_multivariateGaussian 0 hS M 0

/-- **Linear images in the multivariate central limit theorem, centred form.** Let
`ξ 0, ξ 1, …` be independent, identically distributed and square-integrable random vectors with
covariance matrix `S = covMatrix (P.map (ξ 0))`, and let `M` be a real matrix sending the mean of
`ξ 0` to `0`. Then `(√t)⁻¹ • M (∑_{i < t} ξ i)` converges in law to any random vector `Z` with law
`multivariateGaussian 0 (M * S * Mᵀ)`. -/
theorem tendstoInDistribution_inv_sqrt_smul_toEuclideanLin_sum (M : Matrix κ ι ℝ)
    (hindep : iIndepFun ξ P) (hident : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P) (hmean : M.toEuclideanLin P[ξ 0] = 0)
    (hZ : HasLaw Z (multivariateGaussian 0 (M * covMatrix (P.map (ξ 0)) * Mᵀ)) P') :
    TendstoInDistribution
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • M.toEuclideanLin (∑ i ∈ range t, ξ i ω))
      atTop Z (fun _ ↦ P) P' := by
  simpa only [map_sub, map_smul, hmean, smul_zero, sub_zero] using
    M.tendstoInDistribution_inv_sqrt_smul_toEuclideanLin_sum_sub hindep hident hL2 hZ

end Matrix
