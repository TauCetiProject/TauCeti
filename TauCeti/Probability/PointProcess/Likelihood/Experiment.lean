/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Poisson.LogLinear
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.SqrtLog
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict

/-!
# Poisson experiments, their log-likelihood and their Fisher information

A parametric intensity is a family `ρ : Θ → S → ℝ≥0` of intensity functions against a reference
measure `μ` on `S`. Observed on a window `W`, it defines the experiment `ϑ ↦ Π_ϑ`, where `Π_ϑ` is
the Poisson law on `W` with intensity `ρ ϑ · μ`. Its log-likelihood against the Poisson law with
intensity `μ` is `∑_{u ∈ x} log ρ(ϑ, u) - ∫_W (ρ(ϑ, ·) - 1) dμ`.

For a parameter in a real Hilbert space, the normalised derivative `Ψ'(v, ϑ, x)` is the gradient
in `v` of `2 √(ρ(v, x) / ρ(ϑ, x))`, which is `(ρ(v, x) ρ(ϑ, x))^{-1/2} ∇_v ρ(v, x)`. On the
diagonal it is the score `∇ρ / ρ = ∇ log ρ` of the intensity, and the Fisher information matrix of
the experiment is `∫_W Ψ' Ψ'ᵀ ρ dμ = ∫_W ∇ρ ∇ρᵀ / ρ dμ`.

## Main definitions

* `TauCeti.poissonExperiment μ W ρ ϑ`: the Poisson law on `W` with intensity `ρ ϑ · μ`.
* `TauCeti.poissonLogLikelihood μ W ρ ϑ x`: the log-likelihood.
* `TauCeti.psiDot ρ v ϑ x`: the derivative `Ψ'(v, ϑ, x)`.
* `TauCeti.poissonFisherInformation μ W ρ ϑ`: the Fisher information matrix.

## Main results

* `TauCeti.isProbabilityMeasure_poissonExperiment_iff`: on a window of finite measure, the
  experiment consists of probability measures where the intensity is integrable.
* `TauCeti.poissonConfigDensity_eq_exp_poissonLogLikelihood`: the Poisson density is the
  exponential of the log-likelihood.
* `TauCeti.poissonExperiment_eq_withDensity`: for an atomless reference measure, the
  exponential of the log-likelihood is the density of the experiment.
* `TauCeti.psiDot_eq_smul_gradient`, `TauCeti.psiDot_self`, `TauCeti.psiDot_self_eq_gradient_log`:
  the formulas for `Ψ'`.
* `TauCeti.poissonFisherInformation_apply_eq`: the entries `∫_W ∂ᵢρ ∂ⱼρ / ρ dμ`.
* `TauCeti.poissonLogLikelihood_logLinear`, `TauCeti.psiDot_logLinear`,
  `TauCeti.poissonFisherInformation_logLinear`: for the log-linear intensity `e^{⟪θ, C u⟫}` these
  are the log-likelihood `logLinearLogLik`, the covariate `C` and the matrix of `logLinearFisher`.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, condition B2, p. 50.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Gradient RealInnerProductSpace TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-! ### The experiment and its log-likelihood -/

section Experiment

variable {Θ : Type*}

/-- The **Poisson experiment** of a parametric intensity `ρ` on the window `W`: at the parameter
`ϑ`, the Poisson law on `W` with intensity `ρ ϑ · μ`. It is the zero measure when that intensity
has infinite mass on `W`. -/
def poissonExperiment (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ) :
    Measure (Finset S) :=
  poissonConfigLaw (μ.withDensity fun u ↦ (ρ ϑ u : ℝ≥0∞)) W

theorem poissonExperiment_def (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ) :
    poissonExperiment μ W ρ ϑ = poissonConfigLaw (μ.withDensity fun u ↦ (ρ ϑ u : ℝ≥0∞)) W :=
  (rfl)

/-- On a window of finite measure, the Poisson experiment at `ϑ` is a probability measure exactly
when the intensity `ρ ϑ` has finite integral over `W`. -/
theorem isProbabilityMeasure_poissonExperiment_iff {μ : Measure S} {W : Set S} (hW : μ W ≠ ∞)
    {ρ : Θ → S → ℝ≥0} {ϑ : Θ} :
    IsProbabilityMeasure (poissonExperiment μ W ρ ϑ) ↔ ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞ := by
  rw [poissonExperiment_def, ← withDensity_apply_of_ne_top _ hW]
  refine ⟨fun h htop ↦ ?_, isProbabilityMeasure_poissonConfigLaw _⟩
  rw [poissonConfigLaw_eq_zero_of_measure_eq_top _ htop] at h
  exact h.ne_zero _ rfl

/-- The **Poisson log-likelihood** `∑_{u ∈ x} log ρ(ϑ, u) - ∫_W (ρ(ϑ, ·) - 1) dμ` of a parametric
intensity `ρ` against the Poisson law with intensity `μ` on `W`. The integral is the Bochner
integral, so it is `0` where `ρ ϑ - 1` is not integrable on `W`, and `log 0 = 0`. -/
def poissonLogLikelihood (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ)
    (x : Finset S) : ℝ :=
  ∑ u ∈ x, Real.log (ρ ϑ u) - ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ

theorem poissonLogLikelihood_def (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ)
    (x : Finset S) : poissonLogLikelihood μ W ρ ϑ x =
      ∑ u ∈ x, Real.log (ρ ϑ u) - ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ :=
  (rfl)

/-- The log-likelihood of the empty configuration is `-∫_W (ρ(ϑ, ·) - 1) dμ`. -/
@[simp]
theorem poissonLogLikelihood_empty (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ) :
    poissonLogLikelihood μ W ρ ϑ ∅ = -∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ := by
  simp [poissonLogLikelihood_def]

/-- **The Poisson density is the exponential of the log-likelihood.** On a window `W` of finite
measure, for an intensity `ρ ϑ` with finite integral over `W`, this holds at every configuration
of points at which the intensity is positive. -/
theorem poissonConfigDensity_eq_exp_poissonLogLikelihood (μ : Measure S) {W : Set S}
    (hW : μ W ≠ ∞) (ρ : Θ → S → ℝ≥0) (ϑ : Θ) (hm : AEMeasurable (ρ ϑ) (μ.restrict W))
    (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) {x : Finset S} (hpos : ∀ u ∈ x, 0 < ρ ϑ u) :
    poissonConfigDensity μ W (ρ ϑ) x =
      ENNReal.ofReal (Real.exp (poissonLogLikelihood μ W ρ ϑ x)) := by
  have hprod : ∏ u ∈ x, (ρ ϑ u : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (∑ u ∈ x, Real.log (ρ ϑ u))) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [Real.exp_log (NNReal.coe_pos.2 (hpos u hu)), ENNReal.ofReal_coe_nnreal]
  have hint : ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ = (∫⁻ u in W, ρ ϑ u ∂μ).toReal - (μ W).toReal := by
    have hi := integrable_toReal_of_lintegral_ne_top hm.coe_nnreal_ennreal hρW
    have hI := integral_toReal hm.coe_nnreal_ennreal (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)
    simp only [ENNReal.coe_toReal] at hi hI
    rw [integral_sub hi (integrableOn_const hW), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hI]
  rw [poissonConfigDensity_def, ENNReal.ofReal_exp_mul_expNeg _ hρW, hprod,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, poissonLogLikelihood_def, hint]
  congr 2
  ring

/-- **The likelihood of a Poisson experiment.** For a reference measure without atoms in a window
`W` of finite measure, and an intensity `ρ ϑ` that is a.e. measurable, positive almost everywhere
on `W` and has finite integral there, the experiment at `ϑ` has density `e^{ℓ(ϑ, x)}` against the
Poisson law with intensity `μ` on `W`, where `ℓ` is the log-likelihood. -/
theorem poissonExperiment_eq_withDensity [MeasurableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) (ρ : Θ → S → ℝ≥0) (ϑ : Θ)
    (hm : AEMeasurable (ρ ϑ) (μ.restrict W)) (hpos : ∀ᵐ u ∂μ.restrict W, 0 < ρ ϑ u)
    (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) :
    poissonExperiment μ W ρ ϑ = (poissonConfigLaw μ W).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (poissonLogLikelihood μ W ρ ϑ x)) := by
  -- replace `ρ ϑ` by a measurable intensity that agrees with it almost everywhere on `W`
  have hmk : (fun u ↦ (ρ ϑ u : ℝ≥0∞)) =ᵐ[μ.restrict W] fun u ↦ (hm.mk _ u : ℝ≥0∞) :=
    hm.ae_eq_mk.fun_comp _
  have hrestrict : (μ.withDensity fun u ↦ (ρ ϑ u : ℝ≥0∞)).restrict W =
      (μ.withDensity fun u ↦ (hm.mk _ u : ℝ≥0∞)).restrict W := by
    rw [restrict_withDensity_of_ne_top _ hW, restrict_withDensity_of_ne_top _ hW,
      withDensity_congr_ae hmk]
  rw [poissonExperiment_def, poissonConfigLaw_congr hrestrict,
    poissonConfigLaw_withDensity_eq μ hW hm.measurable_mk]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_forall_mem_poissonConfigLaw μ W hpos,
    ae_forall_mem_poissonConfigLaw μ W hmk] with x hx hxmk
  rw [← poissonConfigDensity_eq_exp_poissonLogLikelihood μ hW ρ ϑ hm hρW hx,
    poissonConfigDensity_def, poissonConfigDensity_def, lintegral_congr_ae hmk,
    Finset.prod_congr rfl hxmk]

end Experiment

/-! ### The score -/

section Score

omit [MeasurableSpace S]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Kutoyants' derivative `Ψ'(v, ϑ, x)`: the gradient in `v` of `2 √(ρ(v, x) / ρ(ϑ, x))`. At
`v = ϑ` it is the score of the intensity at the point `x`. -/
def psiDot (ρ : E → S → ℝ≥0) (v ϑ : E) (x : S) : E :=
  ∇ (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) v

theorem psiDot_def (ρ : E → S → ℝ≥0) (v ϑ : E) (x : S) :
    psiDot ρ v ϑ x = ∇ (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) v :=
  (rfl)

/-- The derivative `Ψ'(v, ϑ, x)` is `(ρ(v, x) ρ(ϑ, x))^{-1/2} ∇_v ρ(v, x)`, for every intensity:
both sides are `0` where an intensity vanishes or `ρ(·, x)` is not differentiable at `v`. -/
theorem psiDot_eq_smul_gradient (ρ : E → S → ℝ≥0) (v ϑ : E) (x : S) :
    psiDot ρ v ϑ x = (√((ρ v x : ℝ) * ρ ϑ x))⁻¹ • ∇ (fun w ↦ (ρ w x : ℝ)) v := by
  have hfun : (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) =
      (2 * (√(ρ ϑ x : ℝ))⁻¹) • fun w ↦ √(ρ w x : ℝ) := by
    ext w
    rw [Real.sqrt_div' _ (NNReal.coe_nonneg _), Pi.smul_apply, smul_eq_mul]
    ring
  rw [psiDot_def, hfun, gradient_const_smul, gradient_sqrt, smul_smul,
    Real.sqrt_mul (NNReal.coe_nonneg _), starRingEnd_apply, star_trivial, mul_inv, mul_inv]
  congr 1
  ring

/-- On the diagonal, `Ψ'` is the score `ρ⁻¹ ∇ρ`. -/
theorem psiDot_self (ρ : E → S → ℝ≥0) (ϑ : E) (x : S) :
    psiDot ρ ϑ ϑ x = (ρ ϑ x : ℝ)⁻¹ • ∇ (fun w ↦ (ρ w x : ℝ)) ϑ := by
  rw [psiDot_eq_smul_gradient, Real.sqrt_mul_self (NNReal.coe_nonneg _)]

/-- On the diagonal, where the intensity is differentiable in the parameter, `Ψ'` is the gradient
of its logarithm. -/
theorem psiDot_self_eq_gradient_log {ρ : E → S → ℝ≥0} {ϑ : E} {x : S}
    (hd : DifferentiableAt ℝ (fun w ↦ (ρ w x : ℝ)) ϑ) :
    psiDot ρ ϑ ϑ x = ∇ (fun w ↦ Real.log (ρ w x)) ϑ := by
  rw [psiDot_self, gradient_log hd]

end Score

/-! ### The Fisher information -/

section Fisher

variable {ι : Type*} [Fintype ι]

/-- The **Fisher information matrix** `∫_W Ψ' Ψ'ᵀ ρ dμ` of the Poisson experiment, with
`Ψ' = Ψ'(ϑ, ϑ, ·)` and `ρ = ρ ϑ`. An entry whose integrand is not integrable on `W` is `0`. -/
def poissonFisherInformation (μ : Measure S) (W : Set S) (ρ : EuclideanSpace ℝ ι → S → ℝ≥0)
    (ϑ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  .of fun i j ↦ ∫ x in W, psiDot ρ ϑ ϑ x i * psiDot ρ ϑ ϑ x j * ρ ϑ x ∂μ

theorem poissonFisherInformation_apply (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) (i j : ι) :
    poissonFisherInformation μ W ρ ϑ i j =
      ∫ x in W, psiDot ρ ϑ ϑ x i * psiDot ρ ϑ ϑ x j * ρ ϑ x ∂μ :=
  (rfl)

/-- The Fisher information is `∫_W ∇ρ ∇ρᵀ / ρ dμ`. -/
theorem poissonFisherInformation_apply_eq (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) (i j : ι) :
    poissonFisherInformation μ W ρ ϑ i j =
      ∫ x in W, ∇ (fun w ↦ (ρ w x : ℝ)) ϑ i * ∇ (fun w ↦ (ρ w x : ℝ)) ϑ j / ρ ϑ x ∂μ := by
  rw [poissonFisherInformation_apply]
  congr 1 with x
  simp only [psiDot_self, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_ne (ρ ϑ x : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- The Fisher information matrix is symmetric. -/
theorem isSymm_poissonFisherInformation (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) :
    (poissonFisherInformation μ W ρ ϑ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, poissonFisherInformation_apply, mul_comm (psiDot ρ ϑ ϑ _ i)]

end Fisher

/-! ### The log-linear intensity -/

section LogLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For the log-linear intensity `e^{⟪θ, C u⟫}`, integrable on a window of finite measure, the
Poisson log-likelihood is `logLinearLogLik`. -/
theorem poissonLogLikelihood_logLinear (μ : Measure S) {W : Set S} (hW : μ W ≠ ∞) {C : S → E}
    {θ : E} (hi : Integrable (fun u ↦ Real.exp ⟪θ, C u⟫) (μ.restrict W)) (x : Finset S) :
    poissonLogLikelihood μ W (fun θ u ↦ (Real.exp ⟪θ, C u⟫).toNNReal) θ x =
      logLinearLogLik μ W C x θ := by
  simp only [poissonLogLikelihood_def, logLinearLogLik_def, Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.log_exp]
  rw [integral_sub hi (integrableOn_const hW), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def]
  ring

omit [MeasurableSpace S] in
/-- For the log-linear intensity `e^{⟪θ, C u⟫}`, the score at `u` is the covariate `C u`. -/
@[simp]
theorem psiDot_logLinear [CompleteSpace E] (C : S → E) (θ : E) (u : S) :
    psiDot (fun θ u ↦ (Real.exp ⟪θ, C u⟫).toNNReal) θ θ u = C u := by
  have hg : HasGradientAt (fun w ↦ Real.exp ⟪w, C u⟫) (Real.exp ⟪θ, C u⟫ • C u) θ := by
    have hl : HasGradientAt (fun w : E ↦ ⟪w, C u⟫) (C u) θ := by
      simpa only [real_inner_comm] using hasGradientAt_inner_const_left (𝕜 := ℝ) (C u) θ
    exact (Real.hasDerivAt_exp _).comp_hasGradientAt hl
  simp only [psiDot_self, Real.coe_toNNReal _ (Real.exp_pos _).le, hg.gradient]
  rw [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- For a covariate `C` such that `e^{⟪θ, C u⟫} ‖C u‖²` is integrable on `W`, in particular for a
bounded one on a window of finite measure, the Fisher information matrix of the log-linear
intensity is the matrix of the operator `logLinearFisher`. -/
theorem poissonFisherInformation_logLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure S) {W : Set S} {C : S → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ ι}
    (hC : AEStronglyMeasurable C (μ.restrict W))
    (hi : Integrable (fun u ↦ Real.exp ⟪θ, C u⟫ * ‖C u‖ ^ 2) (μ.restrict W)) (i j : ι) :
    poissonFisherInformation μ W (fun θ u ↦ (Real.exp ⟪θ, C u⟫).toNNReal) θ i j =
      logLinearFisher μ W C θ (EuclideanSpace.single j 1) i := by
  have hF : Integrable (fun u ↦ Real.exp ⟪θ, C u⟫ • (innerSL ℝ (C u)).smulRight (C u))
      (μ.restrict W) := by
    refine hi.mono' (hC.const_inner.aemeasurable.exp.aestronglyMeasurable.smul
      ((StrongDual.smulRightL ℝ _ _).aestronglyMeasurable_comp₂
        ((innerSL ℝ).continuous.comp_aestronglyMeasurable hC) hC)) (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
  rw [logLinearFisher_def, ContinuousLinearMap.integral_apply hF, poissonFisherInformation_apply]
  refine Eq.trans ?_ ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm
    (hF.apply_continuousLinearMap _))
  congr 1 with u
  simp only [psiDot_logLinear, Real.coe_toNNReal _ (Real.exp_pos _).le, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.proj_apply, PiLp.smul_apply,
    EuclideanSpace.inner_single_right, one_mul, smul_eq_mul, conj_trivial]
  ring

end LogLinear

end TauCeti
