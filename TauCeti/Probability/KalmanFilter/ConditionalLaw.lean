/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.KalmanFilter.GaussianModel
import TauCeti.Probability.Distributions.Gaussian.Conditional.Residual

/-!
# The Kalman filter computes the conditional laws of the state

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

## Implementation notes

The orthogonality principle is proved in the second-order model, which asks every
observation-noise covariance `R j` to be the covariance of `v j`; in the Gaussian model this
holds when `R j` is positive semidefinite. The statements here assume positive definiteness only
up to time `k`. They are reduced to the model in which every `R j` that is not positive
semidefinite is replaced by `0`: both covariances give `v j` the point mass at `0` as its law, so
the random sequences still form a linear Gaussian model, and the filter up to time `k` is
unchanged.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979: §3.1,
  pp. 38–40, equations (1.11) and (1.12), and step 2 of the derivation for the one-step
  prediction.
* Simo Särkkä, *Bayesian Filtering and Smoothing*, Cambridge University Press, 2013,
  Theorem 4.2. Its observations start at time `1`; here the first observation is `y 0`.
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
semidefinite. In the proofs below, the closing `rfl` identifies the fields `A`, `C`, `Q`, `m₀`
and `P₀` of `M.psdNoise`, which are those of `M` by definition. -/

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

/-- The orthogonality principle for the filtering error in a linear Gaussian model whose
observation-noise covariances up to time `k` are positive definite. -/
private theorem filtError_orthogonal (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∫ ω, (x k ω - M.filtMean (fun j ↦ y j ω) k) ∂P = 0 ∧
      (∀ i ≤ k, ∀ (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
        cov[fun ω ↦ ⟪a, x k ω - M.filtMean (fun j ↦ y j ω) k⟫, fun ω ↦ ⟪b, y i ω⟫; P] = 0) ∧
      ∀ a b : EuclideanSpace ℝ ι,
        cov[fun ω ↦ ⟪a, x k ω - M.filtMean (fun j ↦ y j ω) k⟫,
          fun ω ↦ ⟪b, x k ω - M.filtMean (fun j ↦ y j ω) k⟫; P] =
          ⟪a, (M.filtCov k).toEuclideanLin b⟫ := by
  have := h.isProbabilityMeasure
  have hpsd j (hj : j ≤ k) : (M.R j).PosSemidef := (hR j hj).posSemidef
  have := (h.psdNoise.isSecondOrderModel posSemidef_psdNoise_R).filtError_orthogonal k
    fun j hj ↦ psdNoise_R_of_posSemidef (hpsd j hj) ▸ hR j hj
  simpa only [filtMean_psdNoise _ hpsd, filtCov_psdNoise hpsd] using this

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
  have horth (j : Fin (n + 1)) :
      HasCrossCov P (fun ω ↦ X ω - g (obsWindow y n ω)) (fun ω ↦ obsWindow y n ω j) 0 :=
    hasCrossCov_zero_iff.mpr fun a b ↦ by
      simpa using hobs j (Nat.lt_succ_iff.mp j.isLt) a b
  refine ⟨hXW.indepFun_sub_affineMap g horth,
    (hXW.hasGaussianLaw_sub_affineMap g).fst.hasLaw_multivariateGaussian h0 hcov, ?_⟩
  simp_rw [hext]
  exact hXW.condDistrib_ae_eq_multivariateGaussian g h0 (hasCrossCov_iff.mpr hcov) horth

/-- In a linear Gaussian model, the state `x k` and the observations up to time `N` are jointly
Gaussian. -/
private theorem hasGaussianLaw_state_obsWindow (h : M.IsLinearGaussianModel P x y w v)
    (k N : ℕ) : HasGaussianLaw (fun ω ↦ (x k ω, obsWindow y N ω)) P := by
  let T : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × (Fin (N + 1) → EuclideanSpace ℝ κ) →L[ℝ]
      EuclideanSpace ℝ ι × (Fin (N + 1) → EuclideanSpace ℝ κ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  simpa [T] using (h.hasGaussianLaw_state_state_succ_obsWindow k N).map_fun T

/-- The filtering error and the conditional law of the state given the observations up to
time `k`. -/
private theorem filtError_condDistrib [IsFiniteMeasure P] (h : M.IsLinearGaussianModel P x y w v)
    {k : ℕ} (hR : ∀ j ≤ k, (M.R j).PosDef) :
    IndepFun (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k) (obsWindow y k) P ∧
      HasLaw (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k)
        (multivariateGaussian 0 (M.filtCov k)) P ∧
      ∀ᵐ t ∂P.map (obsWindow y k), condDistrib (x k) (obsWindow y k) P t =
        multivariateGaussian (M.filtMean (Function.extend Fin.val t 0) k) (M.filtCov k) := by
  obtain ⟨h0, hobs, hcov⟩ := h.filtError_orthogonal hR
  exact condDistrib_of_error (μ := fun ys ↦ M.filtMean ys k) (h.hasGaussianLaw_state_obsWindow k k)
    (M.exists_affineMap_filtMean k) h0 hobs hcov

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

end IsLinearGaussianModel

end StateSpaceModel

end TauCeti
