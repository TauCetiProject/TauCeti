/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.KalmanFilter.GaussianModel
public import TauCeti.Probability.KalmanFilter.Orthogonality
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The filtered mean is the best affine estimator

In the second-order linear state-space model (`TauCeti.StateSpaceModel.IsSecondOrderModel`),
with positive definite observation-noise covariances, the filtered mean `x̂(k|k)` of the Kalman
filter is an affine function of the observations `y 0, …, y k`, and no other affine function of
these observations estimates the state `x k` with a smaller mean squared error. No distributional
assumption is made: only the means, covariances and the absence of correlations between the
initial state and the noises enter.

The reason is the orthogonality principle
(`TauCeti.StateSpaceModel.IsSecondOrderModel.filtError_orthogonal`): the filtering error
`x k - x̂(k|k)` has mean zero and is uncorrelated with every observation `y i`, `i ≤ k`, hence
with every affine function of them. For an affine estimator `g`, the difference
`x̂(k|k) - g (y 0, …, y k)` is such a function, so the mean squared error of `g` splits as
`trace P(k|k) + E ‖x̂(k|k) - g (y 0, …, y k)‖²`, and the mean squared error of the filtered mean
itself is `trace P(k|k)`.

Mean squared errors are stated as lower Lebesgue integrals `∫⁻ ‖e‖ₑ ^ 2`, which need no
integrability hypothesis; for affine estimators they are finite, and the decomposition is also
stated for the Bochner integrals.

## Main results

* `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_affineMap_obsWindow`: a square-integrable
  random vector uncorrelated with the observations up to time `k` is uncorrelated with every affine
  function of them.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_filtError_affineMap`: the filtering
  error is uncorrelated with every affine function of the observations up to time `k`.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.integral_norm_sq_filtError`: the mean squared
  filtering error is the trace of the filtered covariance `P(k|k)`.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.integral_norm_sq_sub_affineMap`: the mean squared
  error of an affine estimator is `trace P(k|k)` plus its mean squared distance to the filtered
  mean.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.lintegral_sq_error_filtMean_eq_trace` and
  `TauCeti.StateSpaceModel.IsSecondOrderModel.lintegral_sq_error_filtMean_le_affine`: the mean
  squared error of the filtered mean is `trace P(k|k)`, and no affine function of the
  observations has a smaller one.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979: §5.2,
  Theorem 2.1, for the linear minimum variance estimator from one observation vector, and §5.4,
  p. 105, for the Kalman filter as the linear minimum variance estimator without Gaussianity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace StateSpaceModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace IsSecondOrderModel

variable {M : StateSpaceModel ι κ} {x : ℕ → Ω → EuclideanSpace ℝ ι}
  {y : ℕ → Ω → EuclideanSpace ℝ κ} {w : ℕ → Ω → EuclideanSpace ℝ ι}
  {v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- Every affine function of the observations up to time `k` of a second-order model on a finite
measure space is square integrable. -/
theorem memLp_affineMap_obsWindow [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v)
    {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin (k + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] E) :
    MemLp (fun ω ↦ g (obsWindow y k ω)) 2 P := by
  have hW : MemLp (obsWindow y k) 2 P :=
    memLp_pi_iff.mpr fun j ↦ by simpa using h.memLp_obs j
  rw [g.decomp]
  exact ((LinearMap.toContinuousLinearMap g.linear).comp_memLp' hW).add (memLp_const (g 0))

/-- The filtered mean of a second-order model on a finite measure space is square integrable. -/
theorem memLp_filtMean [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    MemLp (fun ω ↦ M.filtMean (fun j ↦ y j ω) k) 2 P := by
  obtain ⟨g, hg⟩ := M.exists_affineMap_filtMean_obsWindow y k
  simpa only [hg] using h.memLp_affineMap_obsWindow g

/-- The predicted mean of a second-order model on a finite measure space is square
integrable. -/
theorem memLp_predMean [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    MemLp (fun ω ↦ M.predMean (fun j ↦ y j ω) k) 2 P := by
  cases k with
  | zero => simpa using (memLp_const M.m₀ : MemLp (fun _ : Ω ↦ M.m₀) 2 P)
  | succ k => simpa using memLp_toEuclideanLin (M.A k) (h.memLp_filtMean k)

/-- The filtering error `x k - x̂(k|k)` of a second-order model on a finite measure space is
square integrable. -/
theorem memLp_filtError [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    MemLp (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k) 2 P :=
  (h.memLp_state k).sub (h.memLp_filtMean k)

/-- The prediction error `x k - x̂(k|k-1)` of a second-order model on a finite measure space is
square integrable. -/
theorem memLp_predError [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    MemLp (fun ω ↦ x k ω - M.predMean (fun j ↦ y j ω) k) 2 P :=
  (h.memLp_state k).sub (h.memLp_predMean k)

variable [IsProbabilityMeasure P]

/-- In a second-order model on a probability space, a square-integrable random vector that is
uncorrelated with the observations `y 0, …, y k` is uncorrelated with every affine function of
them. -/
theorem hasCrossCov_affineMap_obsWindow (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    {m : Type*} [Fintype m] {U : Ω → EuclideanSpace ℝ m} (hU : MemLp U 2 P)
    (hUy : ∀ i ≤ k, HasCrossCov P U (y i) 0) {p : Type*} [Fintype p] [DecidableEq p]
    (g : (Fin (k + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ p) :
    HasCrossCov P U (fun ω ↦ g (obsWindow y k ω)) 0 :=
  hasCrossCov_affineMap_pi_zero hU (fun j ↦ by simpa using h.memLp_obs j)
    (fun j ↦ by simpa using hUy j (Nat.lt_succ_iff.mp j.isLt)) g

/-- In a second-order model on a probability space whose observation-noise covariances up to
time `k` are positive definite, the filtering error `x k - x̂(k|k)` is uncorrelated with every
affine function of the observations `y 0, …, y k`. -/
theorem hasCrossCov_filtError_affineMap (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) {p : Type*} [Fintype p] [DecidableEq p]
    (g : (Fin (k + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ p) :
    HasCrossCov P (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k)
      (fun ω ↦ g (obsWindow y k ω)) 0 :=
  h.hasCrossCov_affineMap_obsWindow (h.memLp_filtError k)
    (fun i hi ↦ hasCrossCov_zero_iff.mpr ((h.filtError_orthogonal k hR).2.1 i hi)) g

/-- In a second-order model on a probability space whose observation-noise covariances up to
time `k` are positive definite, the mean squared filtering error `E ‖x k - x̂(k|k)‖²` is the
trace of the filtered covariance `P(k|k)`. -/
theorem integral_norm_sq_filtError (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∫ ω, ‖x k ω - M.filtMean (fun j ↦ y j ω) k‖ ^ 2 ∂P = (M.filtCov k).trace := by
  have he := h.memLp_filtError k
  obtain ⟨h0, -, hcov⟩ := h.filtError_orthogonal k hR
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [(hasCrossCov_iff.mpr hcov).integral_inner he he, h0, inner_zero_left, add_zero]

/-- In a second-order model on a probability space whose observation-noise covariances up to
time `k` are positive definite, the mean squared error of an affine function `g` of the
observations `y 0, …, y k` as an estimator of the state `x k` is the trace of the filtered
covariance `P(k|k)` plus the mean squared distance from `g` to the filtered mean `x̂(k|k)`. -/
theorem integral_norm_sq_sub_affineMap (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef)
    (g : (Fin (k + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι) :
    ∫ ω, ‖x k ω - g (obsWindow y k ω)‖ ^ 2 ∂P =
      (M.filtCov k).trace +
        ∫ ω, ‖M.filtMean (fun j ↦ y j ω) k - g (obsWindow y k ω)‖ ^ 2 ∂P := by
  obtain ⟨F, hF⟩ := M.exists_affineMap_filtMean_obsWindow y k
  -- The estimator's error is the filtering error plus `x̂(k|k) - g`, an affine function of the
  -- observations, which the filtering error is uncorrelated with.
  have hd : HasCrossCov P (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k)
      (fun ω ↦ M.filtMean (fun j ↦ y j ω) k - g (obsWindow y k ω)) 0 := by
    simpa only [FunLike.coe_sub, Pi.sub_apply, hF] using
      h.hasCrossCov_filtError_affineMap hR (F - g)
  rw [← h.integral_norm_sq_filtError hR, ← hd.integral_norm_add_sq (h.memLp_filtError k)
    ((h.memLp_filtMean k).sub (h.memLp_affineMap_obsWindow g)) (h.filtError_orthogonal k hR).1]
  simp_rw [sub_add_sub_cancel]

/-- In a second-order model on a probability space whose observation-noise covariances up to
time `k` are positive definite, the mean squared error `E ‖x k - x̂(k|k)‖²` of the filtered mean
is the trace of the filtered covariance `P(k|k)`. -/
theorem lintegral_sq_error_filtMean_eq_trace (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∫⁻ ω, ‖x k ω - M.filtMean (fun j ↦ y j ω) k‖ₑ ^ 2 ∂P =
      ENNReal.ofReal (M.filtCov k).trace := by
  have he := h.memLp_filtError k
  rw [← h.integral_norm_sq_filtError hR,
    (he.integrable_norm_pow two_ne_zero).lintegral_enorm_pow_eq_ofReal_integral.symm]

/-- **The filtered mean is the best affine estimator.** In a second-order model on a probability
space whose observation-noise covariances up to time `k` are positive definite, no affine
function `g` of the observations `y 0, …, y k` estimates the state `x k` with a smaller mean
squared error than the filtered mean `x̂(k|k)`. -/
theorem lintegral_sq_error_filtMean_le_affine (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef)
    (g : (Fin (k + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι) :
    ∫⁻ ω, ‖x k ω - M.filtMean (fun j ↦ y j ω) k‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ‖x k ω - g (obsWindow y k ω)‖ₑ ^ 2 ∂P := by
  have he : MemLp (fun ω ↦ x k ω - g (obsWindow y k ω)) 2 P :=
    (h.memLp_state k).sub (h.memLp_affineMap_obsWindow g)
  rw [h.lintegral_sq_error_filtMean_eq_trace hR,
    (he.integrable_norm_pow two_ne_zero).lintegral_enorm_pow_eq_ofReal_integral,
    h.integral_norm_sq_sub_affineMap hR g]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _))

end IsSecondOrderModel

end StateSpaceModel

end TauCeti
