/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.KalmanFilter.GaussianModel
public import TauCeti.Probability.KalmanFilter.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Second moments of the linear Gaussian state-space model

A linear Gaussian state-space model is a second-order model when its observation-noise
covariance parameters are positive semidefinite. Its primitive variables have finite second
moments, their means and covariances are the model parameters, and their mutual independence
implies the pairwise uncorrelatedness required by the second-order model.

The theorem `TauCeti.StateSpaceModel.IsLinearGaussianModel.isSecondOrderModel` connects the
Gaussian model to the orthogonality principle for the Kalman filter. Positive semidefiniteness
of the observation-noise parameters is necessary: Mathlib's multivariate Gaussian with an
invalid covariance parameter is a point mass and does not have that covariance.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979,
  §3.1 (the Gaussian model) and §3.2 (the second-order model).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.StateSpaceModel.IsLinearGaussianModel

variable {Ω ι κ : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M : StateSpaceModel ι κ} {P : Measure Ω}
  {x w : ℕ → Ω → EuclideanSpace ℝ ι} {y v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- A linear Gaussian model whose observation-noise covariance parameters are positive
semidefinite is a second-order model. Thus the second-order orthogonality principle applies
to Gaussian models, including those with singular initial or process-noise covariances. -/
theorem isSecondOrderModel (h : M.IsLinearGaussianModel P x y w v)
    (hR : ∀ k, (M.R k).PosSemidef) : M.IsSecondOrderModel P x y w v := by
  have := h.isProbabilityMeasure
  have hx := h.hasLaw_init.hasGaussianLaw.memLp_two
  have hw := fun k ↦ (h.hasLaw_w k).hasGaussianLaw.memLp_two
  have hv := fun k ↦ (h.hasLaw_v k).hasGaussianLaw.memLp_two
  refine {
    state_succ := h.state_succ
    obs := h.obs
    memLp_init := hx
    memLp_w := hw
    memLp_v := hv
    integral_init := Probability.integral_of_hasLaw_multivariateGaussian h.hasLaw_init
    integral_w := fun k ↦ Probability.integral_of_hasLaw_multivariateGaussian (h.hasLaw_w k)
    integral_v := fun k ↦ Probability.integral_of_hasLaw_multivariateGaussian (h.hasLaw_v k)
    cov_init := ?_
    cov_w := ?_
    cov_v := ?_
    cov_init_w := ?_
    cov_init_v := ?_
    cov_w_w := ?_
    cov_v_v := ?_
    cov_w_v := ?_ }
  · intro a b
    rw [covariance_inner_eq_inner_covMatrix_map hx, h.hasLaw_init.map_eq,
      Probability.covMatrix_multivariateGaussian _ h.posSemidef_P₀]
  · intro k a b
    rw [covariance_inner_eq_inner_covMatrix_map (hw k), (h.hasLaw_w k).map_eq,
      Probability.covMatrix_multivariateGaussian _ (h.posSemidef_Q k)]
  · intro k a b
    rw [covariance_inner_eq_inner_covMatrix_map (hv k), (h.hasLaw_v k).map_eq,
      Probability.covMatrix_multivariateGaussian _ (hR k)]
  · exact fun k a b ↦ ((h.indepFun_init_w k).comp (by fun_prop) (by fun_prop)).covariance_eq_zero
      (hx.const_inner a) ((hw k).const_inner b)
  · exact fun k a b ↦ ((h.indepFun_init_v k).comp (by fun_prop) (by fun_prop)).covariance_eq_zero
      (hx.const_inner a) ((hv k).const_inner b)
  · exact fun j k hjk a b ↦ ((h.indepFun_w_w hjk).comp (by fun_prop)
      (by fun_prop)).covariance_eq_zero ((hw j).const_inner a) ((hw k).const_inner b)
  · exact fun j k hjk a b ↦ ((h.indepFun_v_v hjk).comp (by fun_prop)
      (by fun_prop)).covariance_eq_zero ((hv j).const_inner a) ((hv k).const_inner b)
  · exact fun j k a b ↦ ((h.indepFun_w_v j k).comp (by fun_prop) (by fun_prop)).covariance_eq_zero
      ((hw j).const_inner a) ((hv k).const_inner b)

end TauCeti.StateSpaceModel.IsLinearGaussianModel
