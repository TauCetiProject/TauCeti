/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density

import TauCeti.Analysis.Analytic.ExponentialIntegral

/-!
# The log-linear Poisson likelihood

For a covariate `C : S → E` with values in a real inner product space, the log-linear intensity
`λ_θ(u) = e^{⟪θ, C u⟫}` defines a Poisson law on a window `W` with density
`poissonConfigDensity μ W λ_θ` against the Poisson law of intensity `μ` on `W`. Its logarithm is
the log-likelihood
`ℓ(θ) = ∑_{u ∈ x} ⟪θ, C u⟫ - ∫_W e^{⟪θ, C u⟫} dμ + μ(W)`.
For a covariate that is a.e. bounded on a window of finite measure, the log-likelihood is
concave, its gradient is the score `∑_{u ∈ x} C u - ∫_W e^{⟪θ, C u⟫} C u dμ`, and the derivative
of the score is minus the Fisher information `∫_W e^{⟪θ, C u⟫} C u C uᵀ dμ`.

## Main definitions

* `TauCeti.logLinearLogLik μ W C x θ`: the log-likelihood `ℓ(θ)`.
* `TauCeti.logLinearScore μ W C x θ`: the score.
* `TauCeti.logLinearFisher μ W C θ`: the Fisher information, as a continuous linear operator.

## Main statements

* `TauCeti.logLinearFisher_apply`: for a bounded covariate on a window of finite measure, the
  Fisher information applied to `v` is `∫_W e^{⟪θ, C u⟫} ⟪C u, v⟫ C u dμ`.
* `TauCeti.integral_exp_inner_eq_zero_of_measure_eq_top`: for a bounded covariate on a window of
  infinite measure, the intensity is not integrable and `∫_W e^{⟪θ, C u⟫} dμ = 0`.
* `TauCeti.poissonConfigDensity_logLinear`: `poissonConfigDensity μ W λ_θ x = e^{ℓ(θ)}`.
* `TauCeti.concaveOn_logLinearLogLik`: the log-likelihood is concave in `θ`.
* `TauCeti.hasGradientAt_logLinearLogLik`: the gradient of the log-likelihood is the score and
  the derivative of the score is minus the Fisher information.

## References

* M. N. M. van Lieshout, *Theory of Spatial Statistics*, CRC Press, 2019, §4.8, (4.10), p. 113.
* J. Møller and R. P. Waagepetersen, *Modern statistics for spatial point processes*,
  Scand. J. Statist. 34 (2007), (42), p. 664.

The log-likelihood and its concavity follow `MSSS/GibbsPointProcesses/PoissonLikelihood.lean`
(`MSSS.logLinearLogLik`, `MSSS.concaveOn_logLinearLogLik`) in B. Braams, `lean-MSSS`,
<https://github.com/bjbraams/lean-MSSS>.
-/

public section

noncomputable section

open MeasureTheory Real Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Poisson log-likelihood `∑_{u ∈ x} ⟪θ, C u⟫ - ∫_W e^{⟪θ, C u⟫} dμ + μ(W)` of the
log-linear intensity `u ↦ e^{⟪θ, C u⟫}` against the Poisson law of intensity `μ` on `W`. The
integral is the Bochner integral, so it is `0` where `u ↦ e^{⟪θ, C u⟫}` is not integrable on
`W`, and `μ(W)` is `0` when `μ(W) = ∞`. -/
def logLinearLogLik (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) : ℝ :=
  ∑ u ∈ x, ⟪θ, C u⟫ - ∫ u in W, exp ⟪θ, C u⟫ ∂μ + (μ W).toReal

theorem logLinearLogLik_def (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) :
    logLinearLogLik μ W C x θ = ∑ u ∈ x, ⟪θ, C u⟫ - ∫ u in W, exp ⟪θ, C u⟫ ∂μ + (μ W).toReal :=
  (rfl)

/-- The log-likelihood vanishes at the zero parameter, where the intensity is `μ` itself. -/
@[simp] theorem logLinearLogLik_zero (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) :
    logLinearLogLik μ W C x 0 = 0 := by
  simp [logLinearLogLik_def, measureReal_def]

/-- The score `∑_{u ∈ x} C u - ∫_W e^{⟪θ, C u⟫} C u dμ` of the log-linear Poisson model. -/
def logLinearScore (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) : E :=
  ∑ u ∈ x, C u - ∫ u in W, exp ⟪θ, C u⟫ • C u ∂μ

theorem logLinearScore_def (μ : Measure S) (W : Set S) (C : S → E) (x : Finset S) (θ : E) :
    logLinearScore μ W C x θ = ∑ u ∈ x, C u - ∫ u in W, exp ⟪θ, C u⟫ • C u ∂μ :=
  (rfl)

/-- The Fisher information `∫_W e^{⟪θ, C u⟫} C u C uᵀ dμ` of the log-linear Poisson model, as the
operator `v ↦ ∫_W e^{⟪θ, C u⟫} ⟪C u, v⟫ C u dμ`. -/
def logLinearFisher (μ : Measure S) (W : Set S) (C : S → E) (θ : E) : E →L[ℝ] E :=
  ∫ u in W, exp ⟪θ, C u⟫ • (innerSL ℝ (C u)).smulRight (C u) ∂μ

theorem logLinearFisher_def (μ : Measure S) (W : Set S) (C : S → E) (θ : E) :
    logLinearFisher μ W C θ = ∫ u in W, exp ⟪θ, C u⟫ • (innerSL ℝ (C u)).smulRight (C u) ∂μ :=
  (rfl)

variable {W : Set S} {C : S → E} {K : ℝ}

/-- For a covariate that is a.e. bounded on a window of infinite measure, the intensity
`u ↦ e^{⟪θ, C u⟫}` is bounded below by a positive constant on `W`, so it is not integrable there
and its Bochner integral over `W` is `0`. -/
theorem integral_exp_inner_eq_zero_of_measure_eq_top {μ : Measure S}
    (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K) (hW : μ W = ∞) (θ : E) :
    ∫ u in W, exp ⟪θ, C u⟫ ∂μ = 0 :=
  integral_exp_inner_eq_zero_of_not_isFiniteMeasure hK
    (fun _ ↦ measure_ne_top (μ.restrict W) univ (by rwa [Measure.restrict_apply_univ])) θ

/-- Applied to a vector `v`, the Fisher information of a covariate that is a.e. bounded on a
window of finite measure is `∫_W e^{⟪θ, C u⟫} ⟪C u, v⟫ C u dμ`. -/
theorem logLinearFisher_apply (μ : Measure S) (hW : μ W ≠ ∞)
    (hC : AEStronglyMeasurable C (μ.restrict W)) (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K) (θ v : E) :
    logLinearFisher μ W C θ v = ∫ u in W, (exp ⟪θ, C u⟫ * ⟪C u, v⟫) • C u ∂μ := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hF : Integrable (fun u ↦ (innerSL ℝ (C u)).smulRight (C u)) (μ.restrict W) := by
    refine .of_bound ((StrongDual.smulRightL ℝ E E).aestronglyMeasurable_comp₂
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable hC) hC) (K * K) ?_
    filter_upwards [hK] with u hu
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact mul_le_mul hu hu (norm_nonneg _) ((norm_nonneg _).trans hu)
  rw [logLinearFisher_def,
    ContinuousLinearMap.integral_apply (integrable_exp_inner_smul hC hK hF θ)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp [smul_smul]

/-- **The log-linear Poisson likelihood.** If the intensity `u ↦ e^{⟪θ, C u⟫}` is integrable on
`W`, the density of the Poisson law with intensity `e^{⟪θ, C u⟫} μ` on `W` against the Poisson
law with intensity `μ` on `W` is `e^{ℓ(θ)}`, with `ℓ = logLinearLogLik μ W C x`. This holds also
when `μ(W) = ∞`, where both sides read `μ(W)` as `0`. -/
theorem poissonConfigDensity_logLinear (μ : Measure S) {θ : E}
    (hi : Integrable (fun u ↦ exp ⟪θ, C u⟫) (μ.restrict W)) (x : Finset S) :
    poissonConfigDensity μ W (fun u ↦ (exp ⟪θ, C u⟫).toNNReal) x =
      ENNReal.ofReal (exp (logLinearLogLik μ W C x θ)) := by
  have hlin : ∫⁻ u in W, ((exp ⟪θ, C u⟫).toNNReal : ℝ≥0∞) ∂μ =
      ENNReal.ofReal (∫ u in W, exp ⟪θ, C u⟫ ∂μ) := by
    simp_rw [ENNReal.ofNNReal_toNNReal]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (exp_pos _).le)).symm
  have hI : 0 ≤ ∫ u in W, exp ⟪θ, C u⟫ ∂μ := integral_nonneg fun _ ↦ (exp_pos _).le
  -- the real identity behind the density
  have hreal : exp ((μ W).toReal - ∫ u in W, exp ⟪θ, C u⟫ ∂μ) * ∏ u ∈ x, exp ⟪θ, C u⟫ =
      exp (logLinearLogLik μ W C x θ) := by
    rw [← exp_sum, ← exp_add, logLinearLogLik_def]
    congr 1
    ring
  rw [poissonConfigDensity_def, hlin, ENNReal.ofReal_exp_mul_expNeg _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hI, ← hreal, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le]
  simp_rw [ENNReal.ofNNReal_toNNReal]

/-- **Concavity of the log-linear Poisson log-likelihood.** For a covariate that is a.e. bounded
on `W`, `θ ↦ ℓ(θ)` is concave. When `μ(W) = ∞` the intensity is nowhere integrable on `W` and
`ℓ` is linear. -/
theorem concaveOn_logLinearLogLik (μ : Measure S) (hC : AEStronglyMeasurable C (μ.restrict W))
    (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K) (x : Finset S) :
    ConcaveOn ℝ univ (logLinearLogLik μ W C x) := by
  have hZ : ConvexOn ℝ univ fun θ ↦ ∫ u in W, exp ⟪θ, C u⟫ ∂μ := by
    by_cases hW : μ W = ∞
    · -- On a window of infinite measure the intensity is nowhere integrable.
      simpa only [integral_exp_inner_eq_zero_of_measure_eq_top hK hW] using
        convexOn_const (0 : ℝ) convex_univ
    · have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
      refine integral_convexOn_of_integrand_ae convex_univ (ae_of_all _ fun u ↦ ?_)
        fun θ _ ↦ integrable_exp_inner hC hK θ
      exact convexOn_exp.comp_linearMap ((innerₛₗ ℝ).flip (C u))
  have hlin : ConcaveOn ℝ univ fun θ ↦ ∑ u ∈ x, ⟪θ, C u⟫ + (μ W).toReal := by
    refine (((innerₛₗ ℝ (∑ u ∈ x, C u)).concaveOn convex_univ).add_const (μ W).toReal).congr ?_
    intro θ _
    simp [real_inner_comm]
  exact (hlin.sub hZ).congr fun θ _ ↦ by simp only [Pi.sub_apply, logLinearLogLik_def]; ring

/-- **Score and Fisher information.** For a covariate that is a.e. bounded on a window of finite
measure, the gradient of the log-likelihood `ℓ` is the score, and the derivative of the score is
minus the Fisher information. -/
theorem hasGradientAt_logLinearLogLik [CompleteSpace E] (μ : Measure S) (hW : μ W ≠ ∞)
    (hC : AEStronglyMeasurable C (μ.restrict W)) (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K)
    (x : Finset S) (θ : E) :
    HasGradientAt (logLinearLogLik μ W C x) (logLinearScore μ W C x θ) θ ∧
      HasFDerivAt (logLinearScore μ W C x) (-logLinearFisher μ W C θ) θ := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hCi : Integrable C (μ.restrict W) := .of_bound hC K hK
  have hZ := hasFDerivAt_integral_exp_inner_smul hC hK (integrable_const (1 : ℝ)) θ
  have hS := hasFDerivAt_integral_exp_inner_smul hC hK hCi θ
  refine ⟨hasGradientAt_iff_hasFDerivAt.2 ?_, ?_⟩
  · have hlin : HasFDerivAt (fun ζ : E ↦ ∑ u ∈ x, ⟪ζ, C u⟫)
        (innerSL ℝ (∑ u ∈ x, C u)) θ :=
      (innerSL ℝ (∑ u ∈ x, C u)).hasFDerivAt.congr_of_eventuallyEq <| .of_forall fun ζ ↦ by
        simp [real_inner_comm]
    have hD : ∫ u in W, exp ⟪θ, C u⟫ • (innerSL ℝ (C u)).smulRight (1 : ℝ) ∂μ =
        innerSL ℝ (∫ u in W, exp ⟪θ, C u⟫ • C u ∂μ) := by
      rw [← (innerSL ℝ).integral_comp_comm (integrable_exp_inner_smul hC hK hCi θ)]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      ext w
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one,
        innerSL_apply_apply]
      -- The right side is `⟪e^{⟪θ, C u⟫} • C u, w⟫`; `innerSL_apply_apply` does not fire there
      -- because the `ℝ`-module structure on `ℝ` comes from a different instance path.
      exact (real_inner_smul_left _ _ _).symm
    have h := (hlin.sub (by simpa [hD] using hZ)).add_const (μ W).toReal
    rw [← map_sub] at h
    refine (h.congr_of_eventuallyEq (.of_forall (logLinearLogLik_def μ W C x))).congr_fderiv ?_
    ext w
    rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, logLinearScore_def]
  · have h := (hasFDerivAt_const (∑ u ∈ x, C u) θ).sub hS
    rw [zero_sub, ← logLinearFisher_def] at h
    exact h.congr_of_eventuallyEq (.of_forall (logLinearScore_def μ W C x))

end TauCeti
