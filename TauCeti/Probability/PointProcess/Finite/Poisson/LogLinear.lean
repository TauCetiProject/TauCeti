/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density

import TauCeti.Analysis.Analytic.ExponentialIntegral
import TauCeti.Statistics.ExponentialFamily.Basic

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
  simp_rw [poissonConfigDensity_def, hlin, ENNReal.ofReal_exp_mul_expNeg _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (exp_pos _).le), ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_sum, ← exp_add, logLinearLogLik_def]
  congr 2
  ring

/-- **Concavity of the log-linear Poisson log-likelihood.** For a covariate that is a.e. bounded
on `W`, `θ ↦ ℓ(θ)` is concave. When `μ(W) = ∞` the intensity is nowhere integrable on `W` and
`ℓ` is linear. -/
theorem concaveOn_logLinearLogLik (μ : Measure S) (hC : AEStronglyMeasurable C (μ.restrict W))
    (hK : ∀ᵐ u ∂μ.restrict W, ‖C u‖ ≤ K) (x : Finset S) :
    ConcaveOn ℝ univ (logLinearLogLik μ W C x) := by
  have hZ : ConvexOn ℝ univ fun θ ↦ ∫ u in W, exp ⟪θ, C u⟫ ∂μ := by
    by_cases hW : μ W = ∞
    · -- The intensity is bounded below by a positive constant on a window of infinite measure.
      have h0 (θ : E) : ∫ u in W, exp ⟪θ, C u⟫ ∂μ = 0 := by
        refine integral_undef fun hi ↦ ?_
        have hc := hi.mono (aestronglyMeasurable_const (b := exp (-(‖θ‖ * K)))) <| by
          filter_upwards [hK] with u hu
          rw [norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le, exp_le_exp,
            neg_le]
          exact (neg_le_abs _).trans ((abs_real_inner_le_norm θ (C u)).trans
            (mul_le_mul_of_nonneg_left hu (norm_nonneg θ)))
        have := (integrable_const_iff_isFiniteMeasure (exp_pos _).ne').1 hc
        exact measure_ne_top (μ.restrict W) univ (by rwa [Measure.restrict_apply_univ])
      simpa only [h0] using convexOn_const (0 : ℝ) convex_univ
    · have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
      exact (convexOn_integral_exp_inner (μ.restrict W) C).subset
        (fun θ _ ↦ mem_naturalParameterSpace.2 (integrable_exp_inner hC hK θ)) convex_univ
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
