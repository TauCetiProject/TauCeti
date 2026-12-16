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

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Parametric Poisson experiments and their Fisher information

A parametric family of intensity functions `ρ : Θ → S → ℝ≥0` against a reference measure `μ`
defines, on a window `W`, the *Poisson experiment* `ϑ ↦ poissonExperiment μ W ρ ϑ`: the Poisson
law on `W` with intensity `ρ ϑ · μ`. Its log-likelihood against the Poisson law of `μ` on `W` is
`poissonLogLikelihood μ W ρ ϑ x = ∑_{u ∈ x} log ρ(ϑ, u) - ∫_W (ρ(ϑ, ·) - 1) dμ`.
These are the objects in which local asymptotic normality of Poisson experiments and the
asymptotics of the maximum-likelihood estimator are phrased. The log-linear family
`ρ(ϑ, u) = e^{⟪ϑ, C u⟫}` is treated in `TauCeti.poissonConfigDensity_logLinear`.

For a parameter in a real Hilbert space, Kutoyants' function
`Ψ(v, ϑ, x) = 2 √(ρ(v, x) / ρ(ϑ, x))` has gradient `Ψ'(v, ϑ, x) = psiDot ρ v ϑ x` in `v`. Its value
at `v = ϑ` is the score `∇ log ρ(ϑ, x)`, and the Fisher information of the experiment at a
parameter `ϑ` in `EuclideanSpace ℝ ι` is the matrix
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

* `TauCeti.poissonConfigDensity_eq_exp_poissonLogLikelihood`: the Poisson density
  `poissonConfigDensity μ W (ρ ϑ)` is the exponential of the log-likelihood.
* `TauCeti.poissonExperiment_eq_withDensity_exp_poissonLogLikelihood`: for an intensity that is
  positive almost everywhere on `W`, the experiment has density `exp ∘ poissonLogLikelihood`
  against the Poisson law of `μ` on `W`.
* `TauCeti.psiDot_eq`, `TauCeti.psiDot_self`, `TauCeti.psiDot_self_eq_gradient_log`:
  `Ψ'(v, ϑ, x) = ∇ρ(v, x) / √(ρ(v, x) ρ(ϑ, x))`, so `Ψ'(ϑ, ϑ, x)` is the score.
* `TauCeti.poissonFisherInformation_apply_eq_integral_gradient`: `I(ϑ) = ∫_W ∇ρ ∇ρᵀ / ρ dμ`.
* `TauCeti.posSemidef_poissonFisherInformation`: the Fisher information is positive
  semidefinite.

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

/-- An intensity with finite integral over the window gives a probability measure. -/
theorem isProbabilityMeasure_poissonExperiment [SFinite μ] (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) :
    IsProbabilityMeasure (poissonExperiment μ W ρ ϑ) :=
  isProbabilityMeasure_poissonConfigLaw _ (by rwa [withDensity_apply'])

/-- An intensity with infinite integral over the window gives the zero measure. -/
theorem poissonExperiment_eq_zero [SFinite μ] (hρW : ∫⁻ u in W, ρ ϑ u ∂μ = ∞) :
    poissonExperiment μ W ρ ϑ = 0 :=
  poissonConfigLaw_eq_zero_of_measure_eq_top _ (by rwa [withDensity_apply'])

/-- For a reference measure without atoms in a window of finite measure, the Poisson experiment
has density `poissonConfigDensity μ W (ρ ϑ)` against the Poisson law of `μ` on `W`. -/
theorem poissonExperiment_eq_withDensity [MeasurableEq S] [NullSingletonClass (μ.restrict W)]
    (hW : μ W ≠ ∞) (hρ : Measurable (ρ ϑ)) :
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
    Measurable (poissonLogLikelihood μ W ρ ϑ) := by
  -- A sum over the points is a product in `Multiplicative ℝ`.
  have h := measurable_prod_config (M := Multiplicative ℝ)
    (measurable_ofAdd.comp (Real.measurable_log.comp (measurable_coe_nnreal_real.comp hρ)))
  have heq : poissonLogLikelihood μ W ρ ϑ = fun x ↦
      Multiplicative.toAdd (∏ u ∈ x, Multiplicative.ofAdd (Real.log (ρ ϑ u))) -
        ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ := by
    funext x
    simp [poissonLogLikelihood_def, toAdd_prod]
  rw [heq]
  exact (measurable_toAdd.comp h).sub_const _

/-- **The Poisson density is the exponential of the log-likelihood.** On a window of finite
measure, for an intensity function with finite integral over `W` that is positive at the points
of `x`, `poissonConfigDensity μ W (ρ ϑ) x = exp (poissonLogLikelihood μ W ρ ϑ x)`. -/
theorem poissonConfigDensity_eq_exp_poissonLogLikelihood (hW : μ W ≠ ∞)
    (hρ : AEMeasurable (ρ ϑ) (μ.restrict W)) (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) {x : Finset S}
    (hx : ∀ u ∈ x, 0 < ρ ϑ u) :
    poissonConfigDensity μ W (ρ ϑ) x =
      ENNReal.ofReal (Real.exp (poissonLogLikelihood μ W ρ ϑ x)) := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hm : AEMeasurable (fun u ↦ (ρ ϑ u : ℝ≥0∞)) (μ.restrict W) :=
    measurable_coe_nnreal_ennreal.comp_aemeasurable hρ
  have hint : Integrable (fun u ↦ (ρ ϑ u : ℝ)) (μ.restrict W) := by
    simpa using integrable_toReal_of_lintegral_ne_top hm hρW
  -- The Bochner integral of `ρ ϑ - 1` is the real part of `∫⁻_W ρ ϑ dμ - μ(W)`.
  have hI : ∫ u in W, ((ρ ϑ u : ℝ) - 1) ∂μ = (∫⁻ u in W, ρ ϑ u ∂μ).toReal - (μ W).toReal := by
    rw [integral_sub hint (integrable_const _), integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ, measureReal_def]
    simpa using congrArg (· - (μ W).toReal)
      (integral_toReal hm (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top))
  have hprod : ∏ u ∈ x, (ρ ϑ u : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (∑ u ∈ x, Real.log (ρ ϑ u))) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    refine prod_congr rfl fun u hu ↦ ?_
    rw [Real.exp_log (NNReal.coe_pos.2 (hx u hu)), ENNReal.ofReal_coe_nnreal]
  rw [poissonConfigDensity_def, ENNReal.ofReal_exp_mul_expNeg _ hρW, hprod,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, poissonLogLikelihood_def, hI]
  congr 2
  ring

/-- **The likelihood of a Poisson experiment.** For a reference measure without atoms in a
window of finite measure, and a measurable intensity function with finite integral over `W`
that is positive almost everywhere on `W`, the Poisson experiment has density
`exp ∘ poissonLogLikelihood μ W ρ ϑ` against the Poisson law of `μ` on `W`. -/
theorem poissonExperiment_eq_withDensity_exp_poissonLogLikelihood [MeasurableEq S]
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) (hρ : Measurable (ρ ϑ))
    (hpos : ∀ᵐ u ∂μ.restrict W, 0 < ρ ϑ u) (hρW : ∫⁻ u in W, ρ ϑ u ∂μ ≠ ∞) :
    poissonExperiment μ W ρ ϑ = (poissonConfigLaw μ W).withDensity
      fun x ↦ ENNReal.ofReal (Real.exp (poissonLogLikelihood μ W ρ ϑ x)) := by
  rw [poissonExperiment_eq_withDensity hW hρ]
  exact withDensity_congr_ae ((ae_forall_mem_poissonConfigLaw μ W hpos).mono fun x hx ↦
    poissonConfigDensity_eq_exp_poissonLogLikelihood hW hρ.aemeasurable hρW hx)

end Experiment

/-! ### Kutoyants' function `Ψ'` -/

section PsiDot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Kutoyants' `Ψ'(v, ϑ, x)`: the gradient in `v` of `Ψ(v, ϑ, x) = 2 √(ρ(v, x) / ρ(ϑ, x))`.
At `v = ϑ` it is the score `∇ log ρ(ϑ, x)` (`TauCeti.psiDot_self_eq_gradient_log`). -/
def psiDot (ρ : V → S → ℝ≥0) (v ϑ : V) (x : S) : V :=
  ∇ (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) v

/-- The defining formula of `TauCeti.psiDot`. -/
theorem psiDot_def (ρ : V → S → ℝ≥0) (v ϑ : V) (x : S) :
    psiDot ρ v ϑ x = ∇ (fun w ↦ 2 * √((ρ w x : ℝ) / ρ ϑ x)) v :=
  (rfl)

/-- **Kutoyants' `Ψ'` in terms of the gradient of the intensity.**
`Ψ'(v, ϑ, x) = ∇ρ(v, x) / √(ρ(v, x) ρ(ϑ, x))`, with no differentiability or positivity
hypothesis: where `ρ(v, x) = 0` the point `v` minimizes `Ψ(·, ϑ, x) ≥ 0`, where `ρ(ϑ, x) = 0`
the function `Ψ(·, ϑ, x)` is constant, and elsewhere `Ψ(·, ϑ, x)` is differentiable at `v`
exactly when `ρ(·, x)` is. -/
theorem psiDot_eq (ρ : V → S → ℝ≥0) (v ϑ : V) (x : S) :
    psiDot ρ v ϑ x = (√((ρ v x : ℝ) * ρ ϑ x))⁻¹ • ∇ (fun w ↦ (ρ w x : ℝ)) v := by
  set c : ℝ := (ρ ϑ x : ℝ)
  set g : V → ℝ := fun w ↦ (ρ w x : ℝ)
  rw [psiDot_def]
  rcases (NNReal.coe_nonneg (ρ ϑ x)).eq_or_lt with hc | hc
  · simp [c, ← hc]
  rcases (NNReal.coe_nonneg (ρ v x)).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, Real.sqrt_zero, inv_zero, zero_smul]
    refine gradient_eq_zero_iff.2 (IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun w ↦ ?_))
    simp only [← ha, zero_div, Real.sqrt_zero, mul_zero]
    positivity
  by_cases hd : DifferentiableAt ℝ g v
  · have hG := hasGradientAt_iff_hasFDerivAt.1 hd.hasGradientAt
    have h := ((hG.mul_const c⁻¹).sqrt (by positivity)).const_mul 2
    refine (hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv ?_)).gradient
    rw [map_smulₛₗ, RCLike.conj_to_real, smul_smul, smul_smul]
    congr 1
    have hsc : √c ^ 2 = c := Real.sq_sqrt hc.le
    have : 0 < √c := Real.sqrt_pos.2 hc
    have : 0 < √(ρ v x : ℝ) := Real.sqrt_pos.2 ha
    have hc' : c ≠ 0 := hc.ne'
    simp only [g, Real.sqrt_mul ha.le, Real.sqrt_inv]
    field_simp
    rw [hsc]
  · -- `ρ(·, x) = ρ(ϑ, x) (Ψ / 2)²`, so `Ψ` is not differentiable at `v` either.
    have hΨ : ¬DifferentiableAt ℝ (fun w ↦ 2 * √(g w / c)) v := fun hΨ ↦ hd <| by
      refine (hΨ.pow 2).const_mul (c / 4) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ ?_)
      have hcw : √(g w / c) ^ 2 = g w / c := Real.sq_sqrt (by positivity)
      have hc' : c ≠ 0 := hc.ne'
      simp only [Pi.pow_apply]
      rw [mul_pow, hcw]
      field_simp
      norm_num
    rw [gradient_eq_zero_of_not_differentiableAt hΨ, gradient_eq_zero_of_not_differentiableAt hd,
      smul_zero]

/-- At `v = ϑ`, Kutoyants' `Ψ'` is `∇ρ(ϑ, x) / ρ(ϑ, x)`. -/
theorem psiDot_self (ρ : V → S → ℝ≥0) (ϑ : V) (x : S) :
    psiDot ρ ϑ ϑ x = (ρ ϑ x : ℝ)⁻¹ • ∇ (fun w ↦ (ρ w x : ℝ)) ϑ := by
  rw [psiDot_eq, Real.sqrt_mul_self (NNReal.coe_nonneg _)]

/-- **`Ψ'(ϑ, ϑ, x)` is the score.** For an intensity differentiable in the parameter at `ϑ`,
`Ψ'(ϑ, ϑ, x) = ∇ log ρ(ϑ, x)`. -/
theorem psiDot_self_eq_gradient_log {ρ : V → S → ℝ≥0} {ϑ : V} {x : S}
    (hd : DifferentiableAt ℝ (fun w ↦ (ρ w x : ℝ)) ϑ) :
    psiDot ρ ϑ ϑ x = ∇ (fun w ↦ Real.log (ρ w x)) ϑ := by
  rw [psiDot_self]
  rcases (NNReal.coe_nonneg (ρ ϑ x)).eq_or_lt with hc | hc
  · -- Near `ϑ` the intensity is below `1`, so `ϑ` maximizes `log ρ(·, x) ≤ 0 = log ρ(ϑ, x)`.
    rw [← hc, inv_zero, zero_smul]
    refine (gradient_eq_zero_iff.2 (IsLocalMax.fderiv_eq_zero ?_)).symm
    have h1 : (ρ ϑ x : ℝ) < 1 := by rw [← hc]; exact one_pos
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h1)] with w hw
    rw [← hc, Real.log_zero]
    exact Real.log_nonpos (NNReal.coe_nonneg _) hw.le
  · have hG := hasGradientAt_iff_hasFDerivAt.1 hd.hasGradientAt
    refine ((hasGradientAt_iff_hasFDerivAt.2 ((hG.log hc.ne').congr_fderiv ?_)).gradient).symm
    rw [map_smulₛₗ, RCLike.conj_to_real]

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

end TauCeti
