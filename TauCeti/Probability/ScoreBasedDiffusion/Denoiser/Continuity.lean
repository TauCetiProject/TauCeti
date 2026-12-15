/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.ScoreBasedDiffusion.Denoiser.Basic

/-!
# Joint continuity of the denoiser

Let `μ₀` be a measure on `EuclideanSpace ℝ ι` with a finite first moment, `∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞`. The
denoiser `m(c, s, y) = p(c, s, y)⁻¹ ∫ φ_{s²}(y - c • x) x dμ₀(x)`, with
`p(c, s, y) = ∫ φ_{s²}(y - c • x) dμ₀(x)` the smoothed density, is jointly continuous in the signal
level `c`, the noise level `s` and the point `y` wherever `s ≠ 0`, including at the signal level
`c = 0`. If `μ₀` is a probability measure, then `m(c, s, y)` is the posterior mean of `X ~ μ₀` given
the observation `c • X + s • Z = y`, for an independent standard Gaussian `Z`.

The numerator is continuous by dominated convergence: near a point with `s₀ ≠ 0` the Gaussian
densities `φ_{s²}` are uniformly bounded, so the integrand is bounded by a constant times `‖x‖`. For
a finite nonzero `μ₀` the smoothed density is continuous and positive, so its inverse is
continuous. The zero measure is treated separately: there `p = 0` and the totalized denoiser is
the constant `0`. The same holds for a measure of infinite mass with a finite first moment
(`TauCeti.Probability.smoothedDensity_eq_zero_of_lintegral_enorm_lt_top`).

## Main results

* `TauCeti.Probability.continuousOn_integral_multivariateGaussianPDFReal_smul`: joint continuity
  of the unnormalized posterior mean `∫ φ_{s²}(y - c • x) x dμ₀(x)` on `{s ≠ 0}`, for a finite first
  moment.
* `TauCeti.Probability.continuousOn_denoiser`: joint continuity of the denoiser on `{s ≠ 0}`, for a
  finite first moment.
* `ContinuousOn.denoiser`: the denoiser along continuous signal and noise schedules
  `(t, y) ↦ m(α t, β t, y)` is continuous where `β t ≠ 0`.

## References

* S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. Zhang,
  *Sampling is as easy as learning the score: theory for diffusion models with minimal data
  assumptions*, ICLR (2023), Appendix B.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)}

/-- **Joint continuity of the unnormalized posterior mean.** For a data measure with a finite
first moment, `(c, s, y) ↦ ∫ φ_{s²}(y - c • x) x dμ₀(x)` is jointly continuous on
`{s ≠ 0}`. -/
theorem continuousOn_integral_multivariateGaussianPDFReal_smul (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦
      ∫ x, multivariateGaussianPDFReal 0 (p.2.1 ^ 2 • 1) (p.2.2 - p.1 • x) • x ∂μ₀)
      {p | p.2.1 ≠ 0} := by
  refine fun p₀ hp₀ ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := exists_eventually_norm_multivariateGaussianPDFReal_sq_smul_one_le (ι := ι) hp₀
  have hs : ContinuousAt (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ p.2.1) p₀ := by fun_prop
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖) μ₀ :=
    (integrable_norm_iff aestronglyMeasurable_id).2
      ⟨aestronglyMeasurable_id, by simpa [HasFiniteIntegral] using hμ₀⟩
  exact continuousAt_of_dominated
    (.of_forall fun p ↦ (((continuous_multivariateGaussianPDFReal _ _).comp
      (by fun_prop)).smul continuous_id).aestronglyMeasurable)
    ((hs.eventually hC).mono fun p hp ↦ .of_forall fun x ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hp _) (norm_nonneg x))
    (hint.const_mul C)
    (.of_forall fun x ↦ ((continuousAt_multivariateGaussianPDFReal_sq_smul_one
      (q := (p₀.2.1, p₀.2.2 - p₀.1 • x)) hp₀).comp
        (f := fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ (p.2.1, p.2.2 - p.1 • x))
        (by fun_prop)).smul continuousAt_const)

/-- **Joint continuity of the denoiser.** For a data measure with a finite first moment, the
denoiser `m(c, s, y)` is jointly continuous in `(c, s, y)` on `{s ≠ 0}`; this includes the signal
level `c = 0`, where for a probability measure it is the mean of the data. For the zero measure, and
for a measure of infinite mass, the totalized denoiser is the constant `0`. -/
theorem continuousOn_denoiser (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ denoiser μ₀ p.1 p.2.1 p.2.2)
      {p | p.2.1 ≠ 0} := by
  by_cases hμ : IsFiniteMeasure μ₀
  · rcases eq_zero_or_neZero μ₀ with rfl | _
    · simpa [denoiser_def] using continuousOn_const
    simp only [denoiser_def]
    exact (continuousOn_smoothedDensity.inv₀ fun p hp ↦ (smoothedDensity_pos hp _).ne').smul
      (continuousOn_integral_multivariateGaussianPDFReal_smul hμ₀)
  · exact continuousOn_const.congr fun p _ ↦ denoiser_eq_zero_of_smoothedDensity_eq_zero
      (smoothedDensity_eq_zero_of_lintegral_enorm_lt_top hμ₀ hμ _)

end TauCeti.Probability

open TauCeti.Probability in
/-- **The denoiser along noise schedules.** For a data measure with a finite first moment and
signal and noise schedules `α`, `β` continuous on `S` with `β t ≠ 0` there,
`(t, y) ↦ m(α t, β t, y)` is continuous on `S ×ˢ univ`. -/
theorem ContinuousOn.denoiser {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₀ : Measure (EuclideanSpace ℝ ι)} (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞)
    {α β : ℝ → ℝ} {S : Set ℝ} (hα : ContinuousOn α S)
    (hβ : ContinuousOn β S) (hβS : ∀ t ∈ S, β t ≠ 0) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ denoiser μ₀ (α p.1) (β p.1) p.2)
      (S ×ˢ univ) :=
  (continuousOn_denoiser hμ₀).comp
    ((hα.comp continuousOn_fst fun p (hp : p ∈ S ×ˢ univ) ↦ hp.1).prodMk
      ((hβ.comp continuousOn_fst fun p (hp : p ∈ S ×ˢ univ) ↦ hp.1).prodMk continuousOn_snd))
    fun p (hp : p ∈ S ×ˢ univ) ↦ hβS p.1 hp.1
