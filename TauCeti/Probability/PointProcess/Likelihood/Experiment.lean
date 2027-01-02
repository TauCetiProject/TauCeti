/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density
public import TauCeti.Probability.PointProcess.Finite.Poisson.LogLinear

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.SqrtLog
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Parametric Poisson experiments and their Fisher information

A parametric family of intensity functions `ρ : Θ → S → ℝ≥0` against a reference measure `μ`
defines, on a window `W`, the *Poisson experiment* `ϑ ↦ poissonExperiment μ W ρ ϑ`: the Poisson
law on `W` with intensity `ρ ϑ · μ`. Its log-likelihood against the Poisson law of `μ` on `W` is
`poissonLogLikelihood μ W ρ ϑ x = ∑_{u ∈ x} log ρ(ϑ, u) - ∫_W (ρ(ϑ, ·) - 1) dμ`.
These are the objects in which local asymptotic normality of Poisson experiments and the
asymptotics of the maximum-likelihood estimator are phrased. The log-linear family
`ρ(ϑ, u) = e^{⟪ϑ, C u⟫}` is treated in the final section.

For a parameter in a real Hilbert space, Kutoyants' function
`Ψ(v, ϑ, x) = 2 √(ρ(v, x) / ρ(ϑ, x))` has gradient `Ψ'(v, ϑ, x) = psiDot ρ v ϑ x` in `v`. For an
intensity continuous in the parameter at `ϑ`, its value at `v = ϑ` is the score
`∇ log ρ(ϑ, x)`. The Fisher information of the experiment at a parameter `ϑ` in
`EuclideanSpace ℝ ι` is the matrix
`poissonFisherInformation μ W ρ ϑ = ∫_W Ψ' Ψ'ᵀ ρ(ϑ, ·) dμ = ∫_W ∇ρ ∇ρᵀ / ρ dμ`.
Working with `Ψ'` rather than with the score lets Kutoyants' regularity conditions compare two
parameters `v` and `ϑ`. The formula for `Ψ'` in terms of `∇ρ`, and hence the second expression
for the Fisher information, hold with no differentiability or positivity hypothesis, because
`√` and the inverse vanish at `0` in Mathlib.

## Main definitions

* `TauCeti.poissonExperiment μ W ρ ϑ`: the Poisson law on `W` with intensity `ρ ϑ · μ`.
* `TauCeti.poissonLogLikelihood μ W ρ ϑ x`: the Poisson log-likelihood.
* `TauCeti.psiDot ρ v ϑ x`: the gradient in `v` of `2 √(ρ(v, x) / ρ(ϑ, x))`.
* `TauCeti.poissonFisherInformation μ W ρ ϑ`: the Fisher information matrix.

## Main statements

* `TauCeti.poissonConfigDensity_eq_exp_poissonLogLikelihood`: on a window of finite measure,
  for an a.e. measurable intensity with finite integral that is positive at the points of `x`,
  the Poisson density `poissonConfigDensity μ W (ρ ϑ) x` is the exponential of the log-likelihood.
* `TauCeti.poissonExperiment_eq_withDensity_exp_poissonLogLikelihood`: for an intensity that is
  positive almost everywhere on `W`, the experiment has density `exp ∘ poissonLogLikelihood`
  against the Poisson law of `μ` on `W`.
* `TauCeti.psiDot_eq`, `TauCeti.psiDot_self`, `TauCeti.psiDot_self_eq_gradient_log`:
  `Ψ'(v, ϑ, x) = ∇ρ(v, x) / √(ρ(v, x) ρ(ϑ, x))`, so `Ψ'(ϑ, ϑ, x)` is the score for an intensity
  continuous in the parameter at `ϑ`.
* `TauCeti.poissonFisherInformation_apply_eq_integral_gradient`: `I(ϑ) = ∫_W ∇ρ ∇ρᵀ / ρ dμ`.
* `TauCeti.poissonFisherInformation_smul_measure`, `TauCeti.poissonFisherInformation_const_mul`:
  scaling the reference measure by `c : ℝ≥0∞` scales the information by `c.toReal`, and scaling
  the intensity by `c : ℝ≥0` scales it by `(c : ℝ)`.
* `TauCeti.posSemidef_poissonFisherInformation`: the Fisher information is positive
  semidefinite when its entries are integrable.

* `TauCeti.poissonLogLikelihood_logLinear`, `TauCeti.psiDot_logLinear` and
  `TauCeti.poissonFisherInformation_logLinear` recover the log-linear likelihood, score
  and Fisher information.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, Theorem 1.3, (1.27), p. 28, and condition B2, p. 50.
-/

public section

noncomputable section

open MeasureTheory Filter Finset InnerProductSpace
open scoped ENNReal NNReal Topology TauCeti.FiniteConfiguration Gradient

namespace TauCeti

variable {S Θ : Type*}

/-! ### The Poisson experiment and its log-likelihood -/

section Experiment

variable [MeasurableSpace S] {μ : Measure S} {W : Set S} {ρ : Θ → S → ℝ≥0} {ϑ : Θ}

/-- The Poisson experiment of a parametric family of intensity functions: at the parameter `ϑ`,
the Poisson law on the window `W` with intensity `ρ ϑ · μ`. -/
def poissonExperiment (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ) :
    Measure (Finset S) :=
  poissonConfigLaw (μ.withDensity fun u ↦ (ρ ϑ u : ℝ≥0∞)) W

/-- The defining formula of `TauCeti.poissonExperiment`. -/
theorem poissonExperiment_def (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ) :
    poissonExperiment μ W ρ ϑ = poissonConfigLaw (μ.withDensity fun u ↦ (ρ ϑ u : ℝ≥0∞)) W :=
  (rfl)

/-- The experiment is a probability measure exactly when the intensity measure gives the
window finite mass. For measurable windows, use `withDensity_apply` to express this mass
as the integral of the intensity. For windows of finite reference measure one can instead
use `withDensity_apply_of_ne_top`, and for s-finite measures use `withDensity_apply'`. -/
theorem isProbabilityMeasure_poissonExperiment_iff :
    IsProbabilityMeasure (poissonExperiment μ W ρ ϑ) ↔
      (μ.withDensity fun u ↦ (ρ ϑ u : ℝ≥0∞)) W ≠ ∞ := by
  rw [poissonExperiment_def]
  exact isProbabilityMeasure_poissonConfigLaw_iff _ _

/-- An intensity with finite integral over the window gives a probability measure. -/
theorem isProbabilityMeasure_poissonExperiment [SFinite μ] (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) :
    IsProbabilityMeasure (poissonExperiment μ W ρ ϑ) :=
  isProbabilityMeasure_poissonExperiment_iff.2 (by rwa [withDensity_apply'])

/-- An intensity with infinite integral over the window gives the zero measure. -/
theorem poissonExperiment_eq_zero [SFinite μ] (hρW : ∫⁻ u in W, ρ ϑ u ∂μ = ∞) :
    poissonExperiment μ W ρ ϑ = 0 :=
  poissonConfigLaw_eq_zero_of_measure_eq_top _ (by rwa [withDensity_apply'])

/-- For a reference measure without atoms in a window of finite measure, the Poisson experiment
for an a.e. measurable intensity has density `poissonConfigDensity μ W (ρ ϑ)` against the
Poisson law of `μ` on `W`. -/
theorem poissonExperiment_eq_withDensity [MeasurableEq S] [NullSingletonClass (μ.restrict W)]
    (hW : μ W ≠ ∞) (hρ : AEMeasurable (ρ ϑ) (μ.restrict W)) :
    poissonExperiment μ W ρ ϑ =
      (poissonConfigLaw μ W).withDensity (poissonConfigDensity μ W (ρ ϑ)) :=
  poissonConfigLaw_withDensity_eq μ hW hρ

/-- The Poisson log-likelihood `∑_{u ∈ x} log ρ(ϑ, u) - ∫_W (ρ(ϑ, ·) - 1) dμ` of the
configuration `x` against the Poisson law of `μ` on `W`. The integral is a Bochner integral, so
it is `0` when `ρ ϑ - 1` is not integrable on `W`, and `Real.log 0 = 0`: the log-likelihood is
meaningful for intensities that are positive at the points of `x` and integrable on a window of
finite measure. -/
def poissonLogLikelihood (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ) (x : Finset S) :
    ℝ :=
  ∑ u ∈ x, Real.log (ρ ϑ u) - ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ

/-- The defining formula of `TauCeti.poissonLogLikelihood`. -/
theorem poissonLogLikelihood_def (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0) (ϑ : Θ)
    (x : Finset S) :
    poissonLogLikelihood μ W ρ ϑ x =
      ∑ u ∈ x, Real.log (ρ ϑ u) - ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ :=
  (rfl)

/-- At the empty configuration the log-likelihood is `-∫_W (ρ(ϑ, ·) - 1) dμ`. -/
@[simp] theorem poissonLogLikelihood_empty (μ : Measure S) (W : Set S) (ρ : Θ → S → ℝ≥0)
    (ϑ : Θ) : poissonLogLikelihood μ W ρ ϑ ∅ = -∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ := by
  simp [poissonLogLikelihood_def]

/-- Adding a new point `ξ` to a configuration adds `log ρ(ϑ, ξ)` to the log-likelihood. -/
theorem poissonLogLikelihood_insert [DecidableEq S] (μ : Measure S) (W : Set S)
    (ρ : Θ → S → ℝ≥0) (ϑ : Θ) {x : Finset S} {ξ : S} (hξ : ξ ∉ x) :
    poissonLogLikelihood μ W ρ ϑ (insert ξ x) =
      Real.log (ρ ϑ ξ) + poissonLogLikelihood μ W ρ ϑ x := by
  simp only [poissonLogLikelihood_def, sum_insert hξ]
  ring

/-- The log-likelihood of a measurable intensity function is measurable in the configuration,
for a measurable diagonal. -/
@[fun_prop] theorem measurable_poissonLogLikelihood [MeasurableEq S] (hρ : Measurable (ρ ϑ)) :
    Measurable (poissonLogLikelihood μ W ρ ϑ) :=
  (measurable_sum_config (by fun_prop)).sub_const _

/-- **The Poisson density is the exponential of the log-likelihood.** On a window of finite
measure, for an a.e. measurable intensity function with finite integral over `W` that is positive
at the points of `x`, `poissonConfigDensity μ W (ρ ϑ) x = exp (poissonLogLikelihood μ W ρ ϑ x)`. -/
theorem poissonConfigDensity_eq_exp_poissonLogLikelihood (hW : μ W ≠ ∞)
    (hρ : AEMeasurable (ρ ϑ) (μ.restrict W)) (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) {x : Finset S}
    (hx : ∀ u ∈ x, 0 < ρ ϑ u) :
    poissonConfigDensity μ W (ρ ϑ) x =
      ENNReal.ofReal (Real.exp (poissonLogLikelihood μ W ρ ϑ x)) := by
  have hm : AEMeasurable (fun u ↦ (ρ ϑ u : ℝ≥0∞)) (μ.restrict W) :=
    measurable_coe_nnreal_ennreal.comp_aemeasurable hρ
  have hint : Integrable (fun u ↦ (ρ ϑ u : ℝ)) (μ.restrict W) := by
    simpa using integrable_toReal_of_lintegral_ne_top hm hρW
  -- The Bochner integral of `ρ ϑ - 1` is the real part of `∫⁻_W ρ ϑ dμ - μ(W)`.
  have hI : ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ = (∫⁻ u in W, ρ ϑ u ∂μ).toReal - (μ W).toReal := by
    have h := integral_toReal hm (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)
    simp only [ENNReal.coe_toReal] at h
    rw [setIntegral_sub_const hW hint, smul_eq_mul, mul_one, measureReal_def, h]
  have hprod : ∏ u ∈ x, (ρ ϑ u : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (∑ u ∈ x, Real.log (ρ ϑ u))) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    refine prod_congr rfl fun u hu ↦ ?_
    rw [Real.exp_log (NNReal.coe_pos.2 (hx u hu)), ENNReal.ofReal_coe_nnreal]
  simp only [poissonConfigDensity_def, ENNReal.ofReal_exp_mul_expNeg _ hρW, hprod,
    poissonLogLikelihood_def, hI, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  ring_nf

/-- **The likelihood of a Poisson experiment.** For a reference measure without atoms in a
window of finite measure, and an a.e. measurable intensity with finite integral over `W`
that is positive almost everywhere on `W`, the Poisson experiment has density
`exp ∘ poissonLogLikelihood μ W ρ ϑ` against the Poisson law of `μ` on `W`. -/
theorem poissonExperiment_eq_withDensity_exp_poissonLogLikelihood [MeasurableEq S]
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞)
    (hρ : AEMeasurable (ρ ϑ) (μ.restrict W)) (hpos : ∀ᵐ u ∂μ.restrict W, 0 < ρ ϑ u)
    (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) :
    poissonExperiment μ W ρ ϑ = (poissonConfigLaw μ W).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (poissonLogLikelihood μ W ρ ϑ x)) := by
  rw [poissonExperiment_eq_withDensity hW hρ]
  exact withDensity_congr_ae ((ae_forall_mem_poissonConfigLaw μ W hpos).mono fun x hx ↦
    poissonConfigDensity_eq_exp_poissonLogLikelihood hW hρ hρW hx)

end Experiment

/-! ### Kutoyants' function `Ψ'` -/

section PsiDot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Kutoyants' `Ψ'(v, ϑ, x)`: the gradient in `v` of `Ψ(v, ϑ, x) = 2 √(ρ(v, x) / ρ(ϑ, x))`.
For an intensity continuous in the parameter at `ϑ`, its value at `v = ϑ` is the score
`∇ log ρ(ϑ, x)` (`TauCeti.psiDot_self_eq_gradient_log`). -/
def psiDot (ρ : V → S → ℝ≥0) (v ϑ : V) (x : S) : V :=
  ∇ (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) v

/-- The defining formula of `TauCeti.psiDot`. -/
theorem psiDot_def (ρ : V → S → ℝ≥0) (v ϑ : V) (x : S) :
    psiDot ρ v ϑ x = ∇ (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) v :=
  (rfl)

/-- **Kutoyants' `Ψ'` in terms of the gradient of the intensity.**
`Ψ'(v, ϑ, x) = ∇ρ(v, x) / √(ρ(v, x) ρ(ϑ, x))`, with no differentiability or positivity
hypothesis. -/
theorem psiDot_eq (ρ : V → S → ℝ≥0) (v ϑ : V) (x : S) :
    psiDot ρ v ϑ x = (√((ρ v x : ℝ) * ρ ϑ x))⁻¹ • ∇ (fun w ↦ (ρ w x : ℝ)) v := by
  have hfun : (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) =
      (2 * (√(ρ ϑ x : ℝ))⁻¹) • fun w ↦ √(ρ w x : ℝ) := by
    ext w
    rw [Real.sqrt_div' _ (NNReal.coe_nonneg _), Pi.smul_apply, smul_eq_mul]
    ring
  rw [psiDot_def, hfun, gradient_const_smul, gradient_sqrt]
  simp only [smul_smul, conj_trivial, Real.sqrt_mul (NNReal.coe_nonneg _), mul_inv]
  congr 1
  ring

/-- At `v = ϑ`, Kutoyants' `Ψ'` is `∇ρ(ϑ, x) / ρ(ϑ, x)`. -/
theorem psiDot_self (ρ : V → S → ℝ≥0) (ϑ : V) (x : S) :
    psiDot ρ ϑ ϑ x = (ρ ϑ x : ℝ)⁻¹ • ∇ (fun w ↦ (ρ w x : ℝ)) ϑ := by
  rw [psiDot_eq, Real.sqrt_mul_self (NNReal.coe_nonneg _)]

/-- **`Ψ'(ϑ, ϑ, x)` is the score.** For an intensity continuous in the parameter at `ϑ`,
`Ψ'(ϑ, ϑ, x) = ∇ log ρ(ϑ, x)`. -/
theorem psiDot_self_eq_gradient_log {ρ : V → S → ℝ≥0} {ϑ : V} {x : S}
    (hc : ContinuousAt (fun w ↦ (ρ w x : ℝ)) ϑ) :
    psiDot ρ ϑ ϑ x = ∇ (fun w ↦ Real.log (ρ w x)) ϑ := by
  rw [psiDot_self, gradient_log hc]

end PsiDot

/-! ### The Fisher information -/

section FisherInformation

variable [MeasurableSpace S] {ι : Type*} [Fintype ι]

/-- The Fisher information matrix `I(ϑ) = ∫_W Ψ' Ψ'ᵀ ρ(ϑ, ·) dμ` of the Poisson experiment at a
parameter `ϑ` in `EuclideanSpace ℝ ι`, built from Kutoyants' `Ψ'(ϑ, ϑ, ·)`. It is
`∫_W ∇ρ ∇ρᵀ / ρ dμ` (`TauCeti.poissonFisherInformation_apply_eq_integral_gradient`). -/
def poissonFisherInformation (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x in W, psiDot ρ ϑ ϑ x i * psiDot ρ ϑ ϑ x j * ρ ϑ x ∂μ

/-- The entries of `TauCeti.poissonFisherInformation`. -/
theorem poissonFisherInformation_apply (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) (i j : ι) :
    poissonFisherInformation μ W ρ ϑ i j =
      ∫ x in W, psiDot ρ ϑ ϑ x i * psiDot ρ ϑ ϑ x j * ρ ϑ x ∂μ :=
  (rfl)

/-- **The Fisher information in terms of the gradient of the intensity.**
`I(ϑ)ᵢⱼ = ∫_W ∂ᵢρ(ϑ, ·) ∂ⱼρ(ϑ, ·) / ρ(ϑ, ·) dμ`. -/
theorem poissonFisherInformation_apply_eq_integral_gradient (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) (i j : ι) :
    poissonFisherInformation μ W ρ ϑ i j =
      ∫ x in W, ∇ (fun w ↦ (ρ w x : ℝ)) ϑ i * ∇ (fun w ↦ (ρ w x : ℝ)) ϑ j / ρ ϑ x ∂μ := by
  rw [poissonFisherInformation_apply]
  congr 1
  funext x
  rw [psiDot_self]
  rcases (NNReal.coe_nonneg (ρ ϑ x)).eq_or_lt with hc | hc
  · simp [← hc]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp

/-- The Fisher information matrix is symmetric. -/
theorem isSymm_poissonFisherInformation (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) :
    (poissonFisherInformation μ W ρ ϑ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [poissonFisherInformation_apply, mul_comm (psiDot ρ ϑ ϑ _ i)]

/-- Scaling the reference measure by `c` scales the Fisher information by `c.toReal`, which
is zero for `c = ∞`. The case `c = n` is motivated by `n` independent observations on a fixed
window in a Poisson model with finite, atomless intensity measure. -/
theorem poissonFisherInformation_smul_measure (c : ℝ≥0∞) (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) :
    poissonFisherInformation (c • μ) W ρ ϑ = c.toReal • poissonFisherInformation μ W ρ ϑ := by
  ext i j
  simp only [Matrix.smul_apply, poissonFisherInformation_apply, Measure.restrict_smul,
    integral_smul_measure]

/-- Scaling the intensity by `c` scales the Fisher information by `c`. The case `c = n` is
motivated by superposing `n` independent Poisson processes with the same finite, atomless
intensity measure. -/
theorem poissonFisherInformation_const_mul (c : ℝ≥0) (μ : Measure S) (W : Set S)
    (ρ : EuclideanSpace ℝ ι → S → ℝ≥0) (ϑ : EuclideanSpace ℝ ι) :
    poissonFisherInformation μ W (fun θ x ↦ c * ρ θ x) ϑ =
      (c : ℝ) • poissonFisherInformation μ W ρ ϑ := by
  ext i j
  simp only [Matrix.smul_apply, poissonFisherInformation_apply_eq_integral_gradient, smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [NNReal.coe_mul, gradient_const_mul, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_ne (c : ℝ) 0 with hc | hc
  · simp [hc]
  · field_simp

/-- **The Fisher information is positive semidefinite**, as soon as its entries are genuine
integrals: it is the integral over `W` of the positive semidefinite matrices
`ρ(ϑ, ·) Ψ' Ψ'ᵀ`. -/
theorem posSemidef_poissonFisherInformation {μ : Measure S} {W : Set S}
    {ρ : EuclideanSpace ℝ ι → S → ℝ≥0} {ϑ : EuclideanSpace ℝ ι}
    (hint : ∀ i j, Integrable (fun x ↦ psiDot ρ ϑ ϑ x i * psiDot ρ ϑ ϑ x j * ρ ϑ x)
      (μ.restrict W)) :
    (poissonFisherInformation μ W ρ ϑ).PosSemidef := by
  set M : S → Matrix ι ι ℝ := fun x ↦
    (ρ ϑ x : ℝ) • Matrix.vecMulVec (fun i ↦ psiDot ρ ϑ ϑ x i) (fun i ↦ psiDot ρ ϑ ϑ x i)
  have hM (x : S) (i j : ι) : M x i j = psiDot ρ ϑ ϑ x i * psiDot ρ ϑ ϑ x j * ρ ϑ x := by
    simp only [M, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have h := posSemidef_integral (μ := μ.restrict W) (M := M)
    (ae_of_all _ fun x ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul (NNReal.coe_nonneg _))
    fun i j ↦ by simpa only [hM] using hint i j
  convert h using 1
  ext i j
  simp only [Matrix.of_apply, hM, poissonFisherInformation_apply]

end FisherInformation

/-! ### The log-linear intensity -/

section LogLinear

open scoped RealInnerProductSpace

variable [MeasurableSpace S]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For the log-linear intensity `e^{⟪θ, C u⟫}`, integrable on a window of finite measure, the
Poisson log-likelihood is `logLinearLogLik`. -/
theorem poissonLogLikelihood_logLinear (μ : Measure S) {W : Set S} (hW : μ W ≠ ∞) {C : S → E}
    {θ : E} (hi : Integrable (fun u ↦ Real.exp ⟪θ, C u⟫) (μ.restrict W)) (x : Finset S) :
    poissonLogLikelihood μ W (fun θ u ↦ (Real.exp ⟪θ, C u⟫).toNNReal) θ x =
      logLinearLogLik μ W C x θ := by
  simp only [poissonLogLikelihood_def, logLinearLogLik_def, Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.log_exp]
  rw [setIntegral_sub_const hW hi, smul_eq_mul, mul_one, measureReal_def]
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
bounded measurable one on a finite window, the Fisher information matrix of the log-linear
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
