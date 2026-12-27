/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.KalmanFilter.Smoother
import TauCeti.Probability.Distributions.Gaussian.Conditional.Residual

/-!
# The Kalman filter and smoother compute the conditional laws of the state

In the linear Gaussian state-space model (`TauCeti.StateSpaceModel.IsLinearGaussianModel`) whose
observation-noise covariances up to time `k` are positive definite, the conditional law of the
state `x k` given the observations `y 0, …, y k` is the Gaussian law `N(x̂(k|k), P(k|k))` with
the filtered mean and covariance of the Kalman filter, and the conditional law of the next state
`x (k + 1)` given the same observations is `N(x̂(k+1|k), P(k+1|k))`, with the predicted mean and
covariance. The means are evaluated at the observed window `t = (t 0, …, t k)`, read as an
observation sequence by `Function.extend Fin.val t 0`; the filtered and predicted means do not
read the values after time `k`.

The proof goes through the errors of the filter. By the orthogonality principle
(`TauCeti.StateSpaceModel.IsSecondOrderModel.filtError_orthogonal`), the filtering error
`x k - x̂(k|k)` is centred, uncorrelated with every observation up to time `k`, and has covariance
`P(k|k)`. It is jointly Gaussian with the observations, so it is independent of them and has law
`N(0, P(k|k))`; the state is the filtered mean, an affine function of the observations, plus
this independent error. The prediction error `x (k + 1) - x̂(k+1|k)` is treated in the same way.

The smoothing error `x k - x̂(k|N)`, for a horizon `N ≥ k`, is treated in the same way, and the
filtering error is the case `N = k`. Let the observation-noise covariances up to the horizon `N` be
positive definite and the predicted covariances `P(j+1|j)`, `k ≤ j < N`, invertible. Then the
conditional law of `x k` given all the observations `y 0, …, y N` is, for almost every value of
them, `N(x̂(k|N), P(k|N))`, with the mean and covariance of the Rauch–Tung–Striebel smoother. The
law `N(0, P(k|N))` of the smoothing error alone does not need the predicted covariances to be
invertible: if `j`, `k ≤ j < N`, is the first time with `P(j+1|j)` singular, the smoother gain at
time `j` is `0`, so the smoothed mean and covariance at time `k` are those over the horizon `j`.

## Main results

* `TauCeti.StateSpaceModel.IsLinearGaussianModel.indepFun_filtError_obsWindow` and
  `TauCeti.StateSpaceModel.IsLinearGaussianModel.hasLaw_filtError`: the filtering error is
  independent of the observations up to time `k` and has law `N(0, P(k|k))`.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.condDistrib_state_obsWindow`: **the Kalman
  filter**, the conditional law of `x k` given the observations up to time `k` is
  `N(x̂(k|k), P(k|k))`.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.indepFun_predError_obsWindow` and
  `TauCeti.StateSpaceModel.IsLinearGaussianModel.hasLaw_predError`: the prediction error
  `x (k + 1) - x̂(k+1|k)` is independent of the observations up to time `k` and has law
  `N(0, P(k+1|k))`.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.condDistrib_succ_state_obsWindow`: the
  conditional law of `x (k + 1)` given the observations up to time `k` is `N(x̂(k+1|k), P(k+1|k))`.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.indepFun_smoothError_obsWindow`: if the predicted
  covariances `P(j+1|j)`, `k ≤ j < N`, are invertible, the smoothing error `x k - x̂(k|N)` is
  independent of the observations up to time `N`.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.hasLaw_smoothError`: the smoothing error has law
  `N(0, P(k|N))`, also when predicted covariances are singular.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.condDistrib_state_obsWindow_smooth`: **the
  Rauch–Tung–Striebel smoother**, if the predicted covariances `P(j+1|j)`, `k ≤ j < N`, are
  invertible, the conditional law of `x k` given the observations up to time `N` is
  `N(x̂(k|N), P(k|N))` for almost every value of the observations. In
  `TauCeti.StateSpaceModel.IsLinearGaussianModel.condDistrib_state_obsWindow_smooth_of_posDef_Q`
  the predicted covariances are invertible because `P₀` is positive semidefinite, as in every linear
  Gaussian model, and `Q j`, `k ≤ j < N`, and `R j`, `j ≤ N`, are positive definite.

## Implementation notes

The orthogonality principle is proved in the second-order model, which asks every observation-noise
covariance `R j` to be the covariance of `v j`; in the Gaussian model this holds when `R j` is
positive semidefinite. The statements here assume positive definiteness only up to time `k`, or up
to the horizon `N` for the smoother. They are reduced to the model in which every `R j` that is not
positive semidefinite is replaced by `0`: both covariances give `v j` the point mass at `0` as its
law, so the random sequences still form a linear Gaussian model, and the filter up to time `k` and
the smoother over the horizon `N` are unchanged.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979: §3.1,
  pp. 38–40, equations (1.11) and (1.12), and step 2 of the derivation for the one-step
  prediction; §7.4, p. 189, for the smoother.
* H. E. Rauch, F. Tung, C. T. Striebel, *Maximum likelihood estimates of linear dynamic systems*,
  AIAA J. 3 (1965), 1445–1450.
* Simo Särkkä, *Bayesian Filtering and Smoothing*, Cambridge University Press, 2013, Theorem 4.2 and
  Theorem 8.2. Its observations start at time `1`; here the first observation is `y 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω]

namespace StateSpaceModel

variable {ι κ : Type*}

/-! ### Discarding observation-noise covariances that are not positive semidefinite -/

open scoped Classical in
/-- The model `M` with every observation-noise covariance `R j` that is not positive semidefinite
replaced by `0`. -/
private def psdNoise (M : StateSpaceModel ι κ) : StateSpaceModel ι κ :=
  { M with R := fun j ↦ if (M.R j).PosSemidef then M.R j else 0 }

variable {M : StateSpaceModel ι κ}

private theorem psdNoise_R_of_posSemidef {j : ℕ} (hj : (M.R j).PosSemidef) :
    M.psdNoise.R j = M.R j := by
  simp [psdNoise, hj]

private theorem psdNoise_R_of_not_posSemidef {j : ℕ} (hj : ¬(M.R j).PosSemidef) :
    M.psdNoise.R j = 0 := by
  simp [psdNoise, hj]

private theorem posSemidef_psdNoise_R (j : ℕ) : (M.psdNoise.R j).PosSemidef := by
  by_cases hj : (M.R j).PosSemidef
  · rwa [psdNoise_R_of_posSemidef hj]
  · rw [psdNoise_R_of_not_posSemidef hj]
    exact PosSemidef.zero

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/- The filter of `M.psdNoise` agrees with that of `M` as long as the `R j` it reads are positive
semidefinite, and so does its smoother. In the proofs below, the closing `rfl` identifies the fields
`A`, `C`, `Q`, `m₀` and `P₀` of `M.psdNoise`, which are those of `M` by definition. -/

private theorem predCov_psdNoise {k : ℕ} (hR : ∀ j < k, (M.R j).PosSemidef) :
    M.psdNoise.predCov k = M.predCov k := by
  induction k with
  | zero => rw [predCov_zero, predCov_zero]; rfl
  | succ k ih =>
    rw [predCov_succ, predCov_succ, ih fun j hj ↦ hR j (by omega),
      psdNoise_R_of_posSemidef (hR k (by omega))]
    rfl

private theorem filtCov_psdNoise {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosSemidef) :
    M.psdNoise.filtCov k = M.filtCov k := by
  rw [filtCov_def, filtCov_def, predCov_psdNoise fun j hj ↦ hR j hj.le,
    psdNoise_R_of_posSemidef (hR k le_rfl)]
  rfl

private theorem gain_psdNoise {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosSemidef) :
    M.psdNoise.gain k = M.gain k := by
  rw [gain_def, gain_def, predCov_psdNoise fun j hj ↦ hR j hj.le,
    psdNoise_R_of_posSemidef (hR k le_rfl)]
  rfl

variable [DecidableEq ι]

private theorem predMean_psdNoise (ys : ℕ → EuclideanSpace ℝ κ) {k : ℕ}
    (hR : ∀ j < k, (M.R j).PosSemidef) : M.psdNoise.predMean ys k = M.predMean ys k := by
  induction k with
  | zero => rw [predMean_zero, predMean_zero]; rfl
  | succ k ih =>
    rw [predMean_succ, predMean_succ, filtMean_def, filtMean_def, ih fun j hj ↦ hR j (by omega),
      gain_psdNoise fun j hj ↦ hR j (by omega)]
    rfl

private theorem filtMean_psdNoise (ys : ℕ → EuclideanSpace ℝ κ) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosSemidef) : M.psdNoise.filtMean ys k = M.filtMean ys k := by
  rw [filtMean_def, filtMean_def, predMean_psdNoise ys fun j hj ↦ hR j hj.le, gain_psdNoise hR]
  rfl

private theorem smootherGain_psdNoise {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosSemidef) :
    M.psdNoise.smootherGain k = M.smootherGain k := by
  rw [smootherGain_def, smootherGain_def, filtCov_psdNoise hR,
    predCov_psdNoise fun j hj ↦ hR j (by omega)]
  rfl

private theorem smoothMean_smoothCov_psdNoise {N : ℕ} (hR : ∀ j ≤ N, (M.R j).PosSemidef) (k : ℕ) :
    (∀ ys, M.psdNoise.smoothMean ys N k = M.smoothMean ys N k) ∧
      M.psdNoise.smoothCov N k = M.smoothCov N k := by
  simp only [smoothMean_def, smoothCov_def]
  induction N - k with
  | zero =>
    simp only [smoothMeanBack_zero, smoothCovBack_zero, filtMean_psdNoise _ hR,
      filtCov_psdNoise hR, implies_true, and_self]
  | succ i ih =>
    have hR' : ∀ j ≤ N - (i + 1), (M.R j).PosSemidef := fun j hj ↦ hR j (by omega)
    have hR'' : ∀ j < N - (i + 1) + 1, (M.R j).PosSemidef := fun j hj ↦ hR' j (by omega)
    simp only [smoothMeanBack_succ, smoothCovBack_succ, ih, filtMean_psdNoise _ hR',
      filtCov_psdNoise hR', predMean_psdNoise _ hR'', predCov_psdNoise hR'',
      smootherGain_psdNoise hR', implies_true, and_self]

namespace IsLinearGaussianModel

variable {P : Measure Ω} {x w : ℕ → Ω → EuclideanSpace ℝ ι} {y v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- A linear Gaussian model for `M` is one for `M.psdNoise`: an observation-noise covariance that
is not positive semidefinite and `0` both give the noise the point mass at `0` as its law. -/
private theorem psdNoise (h : M.IsLinearGaussianModel P x y w v) :
    M.psdNoise.IsLinearGaussianModel P x y w v where
  __ := h
  hasLaw_v k := by
    by_cases hk : (M.R k).PosSemidef
    · rw [psdNoise_R_of_posSemidef hk]
      exact h.hasLaw_v k
    · rw [psdNoise_R_of_not_posSemidef hk, Probability.multivariateGaussian_zero_right,
        ← multivariateGaussian_of_not_posSemidef _ hk]
      exact h.hasLaw_v k

/-- The orthogonality principle for the prediction error in a linear Gaussian model whose
observation-noise covariances up to time `k` are positive definite. -/
private theorem predError_orthogonal (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∫ ω, (x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)) ∂P = 0 ∧
      (∀ i ≤ k, ∀ (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
        cov[fun ω ↦ ⟪a, x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)⟫,
          fun ω ↦ ⟪b, y i ω⟫; P] = 0) ∧
      ∀ a b : EuclideanSpace ℝ ι,
        cov[fun ω ↦ ⟪a, x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)⟫,
          fun ω ↦ ⟪b, x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)⟫; P] =
          ⟪a, (M.predCov (k + 1)).toEuclideanLin b⟫ := by
  have := h.isProbabilityMeasure
  have hpsd j (hj : j < k + 1) : (M.R j).PosSemidef := (hR j (by omega)).posSemidef
  have := (h.psdNoise.isSecondOrderModel posSemidef_psdNoise_R).predError_orthogonal k
    fun j hj ↦ psdNoise_R_of_posSemidef (hpsd j (by omega)) ▸ hR j hj
  simpa only [predMean_psdNoise _ hpsd, predCov_psdNoise hpsd] using this

/-- The orthogonality principle for the smoothing error in a linear Gaussian model, for `k ≤ N`,
when the observation-noise covariances up to the horizon `N` are positive definite and the predicted
covariances `P(j+1|j)`, `k ≤ j < N`, are invertible. -/
private theorem smoothError_orthogonal (h : M.IsLinearGaussianModel P x y w v) {N k : ℕ}
    (hk : k ≤ N) (hR : ∀ j ≤ N, (M.R j).PosDef)
    (hP : ∀ j, k ≤ j → j < N → IsUnit (M.predCov (j + 1))) :
    ∫ ω, (x k ω - M.smoothMean (fun j ↦ y j ω) N k) ∂P = 0 ∧
      (∀ i ≤ N, ∀ (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
        cov[fun ω ↦ ⟪a, x k ω - M.smoothMean (fun j ↦ y j ω) N k⟫, fun ω ↦ ⟪b, y i ω⟫; P] = 0) ∧
      ∀ a b : EuclideanSpace ℝ ι,
        cov[fun ω ↦ ⟪a, x k ω - M.smoothMean (fun j ↦ y j ω) N k⟫,
          fun ω ↦ ⟪b, x k ω - M.smoothMean (fun j ↦ y j ω) N k⟫; P] =
          ⟪a, (M.smoothCov N k).toEuclideanLin b⟫ := by
  have := h.isProbabilityMeasure
  have hpsd j (hj : j ≤ N) : (M.R j).PosSemidef := (hR j hj).posSemidef
  have := (h.psdNoise.isSecondOrderModel posSemidef_psdNoise_R).smoothError_orthogonal hk
    (fun j hj ↦ psdNoise_R_of_posSemidef (hpsd j hj) ▸ hR j hj)
    fun j hkj hj ↦ (predCov_psdNoise (k := j + 1) fun i hi ↦ hpsd i (by omega)).symm ▸ hP j hkj hj
  simpa only [smoothMean_smoothCov_psdNoise hpsd k] using this

omit [DecidableEq κ] in
/-- The conditional law of `X` given the observations up to time `n`, from an estimate `μ` read
off the observations by an affine map: if `X` and the observations are jointly Gaussian and the
error `X - μ (y 0, …, y n)` is centred, uncorrelated with every `y i`, `i ≤ n`, and has
covariance `S`, then the error is independent of the observations with law `N(0, S)`, and the
conditional law of `X` given the window `t` is `N(μ t, S)`. -/
private theorem condDistrib_of_error [IsFiniteMeasure P] {n : ℕ} {X : Ω → EuclideanSpace ℝ ι}
    {μ : (ℕ → EuclideanSpace ℝ κ) → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hXW : HasGaussianLaw (fun ω ↦ (X ω, obsWindow y n ω)) P)
    (hμ : ∃ g : (Fin (n + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι,
      ∀ ys, μ ys = g fun j ↦ ys j)
    (h0 : ∫ ω, (X ω - μ (fun j ↦ y j ω)) ∂P = 0)
    (hobs : ∀ i ≤ n, ∀ (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
      cov[fun ω ↦ ⟪a, X ω - μ (fun j ↦ y j ω)⟫, fun ω ↦ ⟪b, y i ω⟫; P] = 0)
    (hcov : ∀ a b : EuclideanSpace ℝ ι,
      cov[fun ω ↦ ⟪a, X ω - μ (fun j ↦ y j ω)⟫, fun ω ↦ ⟪b, X ω - μ (fun j ↦ y j ω)⟫; P] =
        ⟪a, S.toEuclideanLin b⟫) :
    IndepFun (fun ω ↦ X ω - μ (fun j ↦ y j ω)) (obsWindow y n) P ∧
      HasLaw (fun ω ↦ X ω - μ (fun j ↦ y j ω)) (multivariateGaussian 0 S) P ∧
      ∀ᵐ t ∂P.map (obsWindow y n),
        condDistrib X (obsWindow y n) P t =
          multivariateGaussian (μ (Function.extend Fin.val t 0)) S := by
  classical
  obtain ⟨g, hg⟩ := hμ
  -- Along the random observations, `μ` is `g` applied to the observation window.
  have hW (ω : Ω) : μ (fun j ↦ y j ω) = g (obsWindow y n ω) :=
    (hg _).trans (congrArg g (funext fun j ↦ (obsWindow_apply y n ω j).symm))
  have hext (t : Fin (n + 1) → EuclideanSpace ℝ κ) : μ (Function.extend Fin.val t 0) = g t := by
    rw [hg]
    exact congrArg g (funext fun j ↦ Fin.val_injective.extend_apply t 0 j)
  simp only [hW] at h0 hobs hcov ⊢
  replace hcov := hasCrossCov_iff.mpr hcov
  have horth (j : Fin (n + 1)) :
      HasCrossCov P (fun ω ↦ X ω - g (obsWindow y n ω)) (fun ω ↦ obsWindow y n ω j) 0 :=
    hasCrossCov_zero_iff.mpr fun a b ↦ by
      simpa using hobs j (Nat.lt_succ_iff.mp j.isLt) a b
  refine ⟨hXW.indepFun_sub_affineMap g horth,
    (hXW.hasGaussianLaw_sub_affineMap g).fst.hasLaw_multivariateGaussian h0 hcov, ?_⟩
  simp_rw [hext]
  exact hXW.condDistrib_ae_eq_multivariateGaussian g h0 hcov horth

/-- The prediction error and the conditional law of the next state given the observations up to
time `k`. -/
private theorem predError_condDistrib [IsFiniteMeasure P] (h : M.IsLinearGaussianModel P x y w v)
    {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosDef) :
    IndepFun (fun ω ↦ x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)) (obsWindow y k) P ∧
      HasLaw (fun ω ↦ x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1))
        (multivariateGaussian 0 (M.predCov (k + 1))) P ∧
      ∀ᵐ t ∂P.map (obsWindow y k), condDistrib (x (k + 1)) (obsWindow y k) P t =
        multivariateGaussian (M.predMean (Function.extend Fin.val t 0) (k + 1))
          (M.predCov (k + 1)) := by
  obtain ⟨h0, hobs, hcov⟩ := h.predError_orthogonal hR
  exact condDistrib_of_error (μ := fun ys ↦ M.predMean ys (k + 1))
    (h.hasGaussianLaw_state_state_succ_obsWindow k k).snd (M.exists_affineMap_predMean (k + 1))
    h0 hobs hcov

/-- The smoothing error and the conditional law of the state at time `k` given the observations up
to the horizon `N`. -/
private theorem smoothError_condDistrib [IsFiniteMeasure P] (h : M.IsLinearGaussianModel P x y w v)
    {N k : ℕ} (hk : k ≤ N) (hR : ∀ j ≤ N, (M.R j).PosDef)
    (hP : ∀ j, k ≤ j → j < N → IsUnit (M.predCov (j + 1))) :
    IndepFun (fun ω ↦ x k ω - M.smoothMean (fun j ↦ y j ω) N k) (obsWindow y N) P ∧
      HasLaw (fun ω ↦ x k ω - M.smoothMean (fun j ↦ y j ω) N k)
        (multivariateGaussian 0 (M.smoothCov N k)) P ∧
      ∀ᵐ t ∂P.map (obsWindow y N), condDistrib (x k) (obsWindow y N) P t =
        multivariateGaussian (M.smoothMean (Function.extend Fin.val t 0) N k)
          (M.smoothCov N k) := by
  obtain ⟨h0, hobs, hcov⟩ := h.smoothError_orthogonal hk hR hP
  exact condDistrib_of_error (μ := fun ys ↦ M.smoothMean ys N k)
    (h.hasGaussianLaw_state_obsWindow k N) (M.exists_affineMap_smoothMean N k) h0 hobs hcov

/-- The filtering error and the conditional law of the state given the observations up to
time `k`. -/
private theorem filtError_condDistrib [IsFiniteMeasure P] (h : M.IsLinearGaussianModel P x y w v)
    {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosDef) :
    IndepFun (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k) (obsWindow y k) P ∧
      HasLaw (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k)
        (multivariateGaussian 0 (M.filtCov k)) P ∧
      ∀ᵐ t ∂P.map (obsWindow y k), condDistrib (x k) (obsWindow y k) P t =
        multivariateGaussian (M.filtMean (Function.extend Fin.val t 0) k) (M.filtCov k) := by
  simpa only [smoothMean_self, smoothCov_self] using
    h.smoothError_condDistrib (le_refl k) hR fun j hkj hjk ↦ absurd hjk hkj.not_gt

/-! ### Filtering -/

/-- In a linear Gaussian model whose observation-noise covariances up to time `k` are positive
definite, the filtering error `x k - x̂(k|k)` is independent of the observations up to time
`k`. -/
theorem indepFun_filtError_obsWindow (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    IndepFun (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k) (obsWindow y k) P := by
  have := h.isProbabilityMeasure
  exact (h.filtError_condDistrib hR).1

/-- In a linear Gaussian model whose observation-noise covariances up to time `k` are positive
definite, the filtering error `x k - x̂(k|k)` has law `N(0, P(k|k))`. -/
theorem hasLaw_filtError (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    HasLaw (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k)
      (multivariateGaussian 0 (M.filtCov k)) P := by
  have := h.isProbabilityMeasure
  exact (h.filtError_condDistrib hR).2.1

/-- **The Kalman filter.** In a linear Gaussian model whose observation-noise covariances up to
time `k` are positive definite, the conditional law of the state `x k` given the observations
`(y 0, …, y k) = t` is the Gaussian law `N(x̂(k|k), P(k|k))`, with the filtered mean evaluated at
the window `t` read as an observation sequence, for almost every `t` under the law of the
observations. -/
theorem condDistrib_state_obsWindow [IsFiniteMeasure P] (h : M.IsLinearGaussianModel P x y w v)
    {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∀ᵐ t ∂P.map (obsWindow y k), condDistrib (x k) (obsWindow y k) P t =
      multivariateGaussian (M.filtMean (Function.extend Fin.val t 0) k) (M.filtCov k) :=
  (h.filtError_condDistrib hR).2.2

/-! ### One-step prediction -/

/-- In a linear Gaussian model whose observation-noise covariances up to time `k` are positive
definite, the prediction error `x (k + 1) - x̂(k+1|k)` is independent of the observations up to
time `k`. -/
theorem indepFun_predError_obsWindow (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    IndepFun (fun ω ↦ x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)) (obsWindow y k) P := by
  have := h.isProbabilityMeasure
  exact (h.predError_condDistrib hR).1

/-- In a linear Gaussian model whose observation-noise covariances up to time `k` are positive
definite, the prediction error `x (k + 1) - x̂(k+1|k)` has law `N(0, P(k+1|k))`. -/
theorem hasLaw_predError (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    HasLaw (fun ω ↦ x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1))
      (multivariateGaussian 0 (M.predCov (k + 1))) P := by
  have := h.isProbabilityMeasure
  exact (h.predError_condDistrib hR).2.1

/-- **One-step prediction.** In a linear Gaussian model whose observation-noise covariances up to
time `k` are positive definite, the conditional law of the next state `x (k + 1)` given the
observations `(y 0, …, y k) = t` is the Gaussian law `N(x̂(k+1|k), P(k+1|k))`, with the predicted
mean evaluated at the window `t` read as an observation sequence, for almost every `t` under the
law of the observations. -/
theorem condDistrib_succ_state_obsWindow [IsFiniteMeasure P]
    (h : M.IsLinearGaussianModel P x y w v) {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∀ᵐ t ∂P.map (obsWindow y k), condDistrib (x (k + 1)) (obsWindow y k) P t =
      multivariateGaussian (M.predMean (Function.extend Fin.val t 0) (k + 1))
        (M.predCov (k + 1)) :=
  (h.predError_condDistrib hR).2.2

/-! ### Fixed-interval smoothing -/

/-- In a linear Gaussian model, let `k ≤ N`, let the observation-noise covariances up to the
horizon `N` be positive definite, and let the predicted covariances `P(j+1|j)`, `k ≤ j < N`, be
invertible. Then the smoothing error `x k - x̂(k|N)` is independent of the observations up to time
`N`. -/
theorem indepFun_smoothError_obsWindow (h : M.IsLinearGaussianModel P x y w v) {N k : ℕ}
    (hk : k ≤ N) (hR : ∀ j ≤ N, (M.R j).PosDef)
    (hP : ∀ j, k ≤ j → j < N → IsUnit (M.predCov (j + 1))) :
    IndepFun (fun ω ↦ x k ω - M.smoothMean (fun j ↦ y j ω) N k) (obsWindow y N) P := by
  have := h.isProbabilityMeasure
  exact (h.smoothError_condDistrib hk hR hP).1

/-- In a linear Gaussian model, let `k ≤ N` and let the observation-noise covariances up to the
horizon `N` be positive definite. Then the smoothing error `x k - x̂(k|N)` has law `N(0, P(k|N))`.
The predicted covariances may be singular: the smoother gain at a time `j` with `P(j+1|j)` singular
is `0`, by `TauCeti.StateSpaceModel.smootherGain_of_not_isUnit`. -/
theorem hasLaw_smoothError (h : M.IsLinearGaussianModel P x y w v) {N k : ℕ} (hk : k ≤ N)
    (hR : ∀ j ≤ N, (M.R j).PosDef) :
    HasLaw (fun ω ↦ x k ω - M.smoothMean (fun j ↦ y j ω) N k)
      (multivariateGaussian 0 (M.smoothCov N k)) P := by
  have := h.isProbabilityMeasure
  obtain ⟨n, hkn, hnN, hP, hmean, hcov⟩ := M.exists_horizon_isUnit_predCov hk
  simp only [hmean, hcov]
  exact (h.smoothError_condDistrib hkn (fun j hj ↦ hR j (hj.trans hnN)) hP).2.1

/-- **The Rauch–Tung–Striebel smoother.** In a linear Gaussian model, let `k ≤ N`, let the
observation-noise covariances up to the horizon `N` be positive definite, and let the predicted
covariances `P(j+1|j)`, `k ≤ j < N`, be invertible. Then the conditional law of the state `x k`
given all the observations `(y 0, …, y N) = t` is the Gaussian law `N(x̂(k|N), P(k|N))`, with the
smoothed mean evaluated at the window `t` read as an observation sequence, for almost every `t`
under the law of the observations. -/
theorem condDistrib_state_obsWindow_smooth [IsFiniteMeasure P]
    (h : M.IsLinearGaussianModel P x y w v) {N k : ℕ} (hk : k ≤ N)
    (hR : ∀ j ≤ N, (M.R j).PosDef) (hP : ∀ j, k ≤ j → j < N → IsUnit (M.predCov (j + 1))) :
    ∀ᵐ t ∂P.map (obsWindow y N), condDistrib (x k) (obsWindow y N) P t =
      multivariateGaussian (M.smoothMean (Function.extend Fin.val t 0) N k) (M.smoothCov N k) :=
  (h.smoothError_condDistrib hk hR hP).2.2

/-- **The Rauch–Tung–Striebel smoother with positive definite process noise.** In a linear Gaussian
model, let `k ≤ N`, let `Q j` be positive definite for `k ≤ j < N` and `R j` for `j ≤ N`. Then the
conditional law of `x k` given `(y 0, …, y N) = t` is `N(x̂(k|N), P(k|N))` for almost every `t`. -/
theorem condDistrib_state_obsWindow_smooth_of_posDef_Q [IsFiniteMeasure P]
    (h : M.IsLinearGaussianModel P x y w v) {N k : ℕ} (hk : k ≤ N)
    (hQ : ∀ j, k ≤ j → j < N → (M.Q j).PosDef) (hR : ∀ j ≤ N, (M.R j).PosDef) :
    ∀ᵐ t ∂P.map (obsWindow y N), condDistrib (x k) (obsWindow y N) P t =
      multivariateGaussian (M.smoothMean (Function.extend Fin.val t 0) N k) (M.smoothCov N k) :=
  h.condDistrib_state_obsWindow_smooth hk hR fun j hkj hj ↦
    (posDef_predCov_succ h.posSemidef_P₀ (fun i _ ↦ h.posSemidef_Q i) (hQ j hkj hj)
      fun i hi ↦ (hR i (by omega)).posSemidef).isUnit

end IsLinearGaussianModel

end StateSpaceModel

end TauCeti
