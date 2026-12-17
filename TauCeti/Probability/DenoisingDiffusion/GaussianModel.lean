/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.DenoisingDiffusion.Posterior
public import TauCeti.Probability.DenoisingDiffusion.ScoreMatching
public import TauCeti.Probability.Distributions.Gaussian.Location

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Gaussian

/-!
# Gaussian reverse models and noise prediction

Given the initial state `x₀` and a noisy state `x`, the noise `noiseOf β t (x₀, x)` can be
recovered exactly when the cumulative signal level is below one. The reverse model only
sees `x`. Its kernel `epsModelKernel` uses a prediction of the noise in place of the actual
noise in the posterior mean, and takes the resulting mean as the parameter of
`TauCeti.gaussianLocationKernel`.

* `klDiv_postKernel_gaussian` splits the divergence from the posterior to the reverse model
  into a variance term and a weighted squared prediction error.
* `klDiv_posterior_gaussian_integral` gives the same split for the posterior-conditioned
  term of the variational objective, averaged over the initial and noisy states.
* `posteriorLoss_minimizer` characterizes equality in the lower bound for the prediction
  error. The optimal prediction is the score of the noisy marginal times the negative
  noise scale, up to null sets for that marginal.

The divergence calculation combines `postMean_eq_noise` with
`TauCeti.klDiv_multivariateGaussian_smul_one` and `TauCeti.klDiv_compProd_right`.
The recovered noise is standard Gaussian and independent of the initial state, so
`noisePrediction_minimizer` applies without any moment condition on the data distribution.

## References

* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equations (8) and (10)–(12).
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped Real

namespace TauCeti.Probability

variable {ι : Type*} {β : ℕ → ℝ} {t : ℕ}
variable [Fintype ι] {μ₀ : Measure (EuclideanSpace ℝ ι)}

/-! ### Gaussian reverse transitions -/

/-- The Gaussian reverse transition with predicted noise `εhat x` and variance `σ ^ 2`.
For measurable predictors its mean is the noise-prediction form of the posterior mean
with the true noise replaced by `εhat x`. -/
def epsModelKernel (β : ℕ → ℝ) (t : ℕ) (σ : ℝ) (εhat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  gaussianLocationKernel _ σ ∘ₖ Kernel.id.map
    (fun x ↦ (√(1 - β t))⁻¹ • (x - (β t / √(1 - alphaBar β t)) • εhat x))

/-- The reverse transition composes the predicted mean with the Gaussian location kernel.
This identity holds for every predictor, without a measurability assumption. -/
theorem epsModelKernel_def (β : ℕ → ℝ) (t : ℕ) (σ : ℝ)
    (εhat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    epsModelKernel β t σ εhat = gaussianLocationKernel _ σ ∘ₖ Kernel.id.map
      (fun x ↦ (√(1 - β t))⁻¹ • (x - (β t / √(1 - alphaBar β t)) • εhat x)) :=
  (rfl)

variable {σ : ℝ} {εhat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- A measurable predictor gives a Markov kernel, including at zero model variance. -/
theorem isMarkovKernel_epsModelKernel (β : ℕ → ℝ) (t : ℕ) (σ : ℝ) (hε : Measurable εhat) :
    IsMarkovKernel (epsModelKernel β t σ εhat) := by
  rw [epsModelKernel_def, Kernel.id_map]
  · infer_instance
  · fun_prop

variable [DecidableEq ι]

/-- At each noisy state the model is an isotropic Gaussian with variance `σ ^ 2`. -/
@[simp]
theorem epsModelKernel_apply (β : ℕ → ℝ) (t : ℕ) (σ : ℝ) (hε : Measurable εhat)
    (x : EuclideanSpace ℝ ι) :
    epsModelKernel β t σ εhat x =
      multivariateGaussian ((√(1 - β t))⁻¹ • (x - (β t / √(1 - alphaBar β t)) • εhat x))
        (σ ^ 2 • 1) := by
  rw [epsModelKernel_def, Kernel.id_map, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
    gaussianLocationKernel_eq_multivariateGaussian]
  fun_prop

/-- **Pointwise Gaussian closed form.** For positive posterior and model variances the
divergence splits into a variance mismatch and the squared noise-prediction error weighted
by `β t ^ 2 / (2 * σ ^ 2 * (1 - β t) * (1 - alphaBar β t))`. For a schedule in `(0, 1)`
these hypotheses on the step hold at every `t ≥ 2`. -/
theorem klDiv_postKernel_gaussian (hβ : β t < 1) (ha : alphaBar β t < 1)
    (hp : 0 < postVar β t) (hσ : σ ≠ 0) (hε : Measurable εhat)
    (x₀ ε : EuclideanSpace ℝ ι) :
    let x := √(alphaBar β t) • x₀ + √(1 - alphaBar β t) • ε
    klDiv (postKernel β t (x₀, x)) (epsModelKernel β t σ εhat x) =
      ENNReal.ofReal (Fintype.card ι / 2 *
        (postVar β t / σ ^ 2 - 1 - Real.log (postVar β t / σ ^ 2)) +
        β t ^ 2 / (2 * σ ^ 2 * (1 - β t) * (1 - alphaBar β t)) * ‖ε - εhat x‖ ^ 2) := by
  dsimp only
  rw [postKernel_apply, epsModelKernel_apply _ _ _ hε, postMean_eq_noise hβ ha,
    klDiv_multivariateGaussian_smul_one _ _ hp (sq_pos_of_ne_zero hσ)]
  -- Subtracting the two means cancels the observed state.
  congr 2
  rw [← smul_sub, sub_sub_sub_cancel_left, ← smul_sub, norm_smul, norm_smul, norm_sub_rev]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_pow,
    Real.sq_sqrt (sub_nonneg.2 hβ.le), Real.sq_sqrt (sub_nonneg.2 ha.le)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable [IsProbabilityMeasure μ₀]

/-- **Integrated Gaussian closed form.** The divergence of the posterior-conditioned joint
law from the corresponding model law is a constant plus a weighted mean squared error.
The predictor must be square integrable at the noisy state, but the initial state need
not have a second moment. -/
theorem klDiv_posterior_gaussian_integral (hβ : β t < 1) (ha : alphaBar β t < 1)
    (hp : 0 < postVar β t) (hσ : σ ≠ 0) (hε : Measurable εhat)
    (hint : MemLp (fun p ↦ εhat p.2) 2 (μ₀ ⊗ₘ noiseKernel (alphaBar β t))) :
    klDiv ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ postKernel β t)
        ((μ₀ ⊗ₘ noiseKernel (alphaBar β t)) ⊗ₘ
          Kernel.prodMkLeft _ (epsModelKernel β t σ εhat)) =
      ENNReal.ofReal (Fintype.card ι / 2 *
        (postVar β t / σ ^ 2 - 1 - Real.log (postVar β t / σ ^ 2)) +
        β t ^ 2 / (2 * σ ^ 2 * (1 - β t) * (1 - alphaBar β t)) *
          ∫ p, ‖noiseOf β t p - εhat p.2‖ ^ 2 ∂(μ₀ ⊗ₘ noiseKernel (alphaBar β t))) := by
  have := isMarkovKernel_epsModelKernel β t σ hε
  rw [klDiv_compProd_right]
  let C := Fintype.card ι / 2 * (postVar β t / σ ^ 2 - 1 - Real.log (postVar β t / σ ^ 2))
  let w := β t ^ 2 / (2 * σ ^ 2 * (1 - β t) * (1 - alphaBar β t))
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (sub_nonneg.2 (Real.log_le_sub_one_of_pos (div_pos hp (sq_pos_of_ne_zero hσ))))
  have hw : 0 ≤ w := div_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hβ.le)) (sub_nonneg.2 ha.le))
  have hZ := (hasLaw_noiseOf (μ₀ := μ₀) ha).memLp IsGaussian.memLp_two_id
  have hL := (hZ.sub hint).norm.integrable_sq
  simp only [Pi.sub_apply] at hL
  have hf : Integrable (fun p ↦ C + w * ‖noiseOf β t p - εhat p.2‖ ^ 2)
      (μ₀ ⊗ₘ noiseKernel (alphaBar β t)) :=
    (integrable_const C).add (hL.const_mul w)
  calc
    _ = ∫⁻ p, ENNReal.ofReal (C + w * ‖noiseOf β t p - εhat p.2‖ ^ 2)
          ∂(μ₀ ⊗ₘ noiseKernel (alphaBar β t)) := by
      refine lintegral_congr fun p ↦ ?_
      rw [Kernel.prodMkLeft_apply]
      simpa only [add_smul_noiseOf ha, Prod.mk.eta] using
        klDiv_postKernel_gaussian hβ ha hp hσ hε p.1 (noiseOf β t p)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf
        (.of_forall fun p ↦ add_nonneg hC (mul_nonneg hw (sq_nonneg _))),
        integral_add (integrable_const C) (hL.const_mul w), integral_const, probReal_univ,
        one_smul, integral_const_mul]

/-! ### Optimal noise prediction -/

/-- The score rescaled by the negative noise scale is square integrable at the noisy state
under the joint forward law, even when the initial state has no second moment. -/
theorem memLp_smul_noisyScore_snd (β : ℕ → ℝ) (t : ℕ) :
    MemLp (fun p ↦ (-√(1 - alphaBar β t) • noisyScore μ₀ √(alphaBar β t) √(1 - alphaBar β t)) p.2)
      2 (μ₀ ⊗ₘ noiseKernel (alphaBar β t)) := by
  by_cases ha : alphaBar β t < 1
  · have h := memLp_noisyScore (μ₀ := μ₀) (c := √(alphaBar β t))
      measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
      (indepFun_prod measurable_id measurable_id) measurable_fst measurable_snd
      (Real.sqrt_pos.2 (sub_pos.2 ha)).ne'
    have hρ := (hasLaw_prodMk_fst_noiseOf (μ₀ := μ₀) ha).memLp_fun_comp h
    simp only [add_smul_noiseOf ha] at hρ
    exact hρ.const_smul _
  · simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (le_of_not_gt ha))]

/-- **The optimal noise predictor is the rescaled score.** Whenever the cumulative signal
level is below one, the error of predicting the recovered noise from the noisy state is
least at the negative noise scale times the score. Equality holds exactly for predictors
agreeing with it almost everywhere for the forward marginal. This includes the first step,
where the posterior variance vanishes. -/
theorem posteriorLoss_minimizer (ha : alphaBar β t < 1) (hε : Measurable εhat)
    (hint : MemLp (fun p ↦ εhat p.2) 2 (μ₀ ⊗ₘ noiseKernel (alphaBar β t))) :
    let εstar := -√(1 - alphaBar β t) • noisyScore μ₀ √(alphaBar β t) √(1 - alphaBar β t)
    let ρ := μ₀ ⊗ₘ noiseKernel (alphaBar β t)
    (∫ p, ‖noiseOf β t p - εstar p.2‖ ^ 2 ∂ρ) ≤ ∫ p, ‖noiseOf β t p - εhat p.2‖ ^ 2 ∂ρ ∧
      ((∫ p, ‖noiseOf β t p - εhat p.2‖ ^ 2 ∂ρ) = (∫ p, ‖noiseOf β t p - εstar p.2‖ ^ 2 ∂ρ) ↔
        εhat =ᵐ[forwardMarginal μ₀ β t] εstar) := by
  intro εstar ρ
  have hX : HasLaw Prod.fst μ₀ ρ := ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩
  have hρ : ρ.map Prod.snd = forwardMarginal μ₀ β t := by
    rw [← Measure.snd, forwardMarginal_def, Measure.snd_compProd]
  have hZ := hasLaw_noiseOf (μ₀ := μ₀) ha
  have hind := (indepFun_iff_hasLaw_prodMk_prod hX hZ).2 (hasLaw_prodMk_fst_noiseOf ha)
  have hs := (Real.sqrt_pos.2 (sub_pos.2 ha)).ne'
  have hm := (continuous_noiseOf (ι := ι) β t).measurable
  have hstar : Measurable εstar := (measurable_noisyScore _ _ _).const_smul _
  have hstar₂ := memLp_smul_noisyScore_snd (μ₀ := μ₀) β t
  let loss := fun g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι ↦
    ∫ p, ‖noiseOf β t p - g p.2‖ ^ 2 ∂ρ
  -- Use the recovered-noise representation of the observation in the score-matching theorem.
  have hmin (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hg : Measurable g)
      (hg₂ : MemLp (fun p ↦ g p.2) 2 ρ) :
      (∀ f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        Measurable f ∧ MemLp (fun p ↦ f p.2) 2 ρ → loss g ≤ loss f) ↔
        g =ᵐ[forwardMarginal μ₀ β t] εstar := by
    have h := noisePrediction_minimizer (c := √(alphaBar β t)) hX hZ hind measurable_fst hm hs hg
    simp only [add_smul_noiseOf ha, isMinOn_iff, Set.mem_ofPred_eq, hρ,
      norm_sub_rev _ (noiseOf β t _)] at h
    exact h hg₂
  have hbest := (hmin εstar hstar hstar₂).2 Filter.EventuallyEq.rfl
  have hle := hbest εhat ⟨hε, hint⟩
  refine ⟨hle, ?_⟩
  rw [← hmin εhat hε hint]
  exact ⟨fun heq f hf ↦ heq.le.trans (hbest f hf),
    fun h ↦ le_antisymm (h εstar ⟨hstar, hstar₂⟩) hle⟩

end TauCeti.Probability
