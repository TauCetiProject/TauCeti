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

The numerator is continuous by dominated convergence
(`continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable` with `g = id`): near a
point with `s₀ ≠ 0` the Gaussian densities `φ_{s²}` are uniformly bounded, so the integrand is
bounded by a constant times `‖x‖`. For a finite nonzero `μ₀` the smoothed density is continuous
and positive, so its inverse is continuous. The zero measure is treated separately: there `p = 0`
and the totalized denoiser is the constant `0`. The same holds for a measure of infinite mass with
a finite first moment
(`smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_lintegral_enorm_lt_top`).

## Main results

* `TauCeti.Probability.continuousOn_denoiser`: joint continuity of the denoiser on `{s ≠ 0}`, for a
  finite first moment.
* `ContinuousOn.denoiser`: the denoiser composed with continuous signal levels, noise levels and
  points, `x ↦ m(α x, β x, y x)`, is continuous where `β x ≠ 0`; for instance
  `(t, y) ↦ m(α t, β t, y)` along continuous signal and noise schedules.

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
      (continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable
        ⟨aestronglyMeasurable_id, hμ₀⟩)
  · exact continuousOn_const.congr fun p _ ↦ denoiser_eq_zero_of_smoothedDensity_eq_zero
      (smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_lintegral_enorm_lt_top hμ hμ₀ _)

end TauCeti.Probability

open TauCeti.Probability in
/-- **The denoiser along continuous parameters.** For a data measure with a finite first moment
and functions `α`, `β`, `y` continuous on a set `S` with `β x ≠ 0` there,
`x ↦ m(α x, β x, y x)` is continuous on `S`. With signal and noise schedules `α`, `β` on a set of
times `S`, this gives the continuity of `(t, y) ↦ m(α t, β t, y)` on `S ×ˢ univ`. -/
theorem ContinuousOn.denoiser {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₀ : Measure (EuclideanSpace ℝ ι)} (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞)
    {X : Type*} [TopologicalSpace X] {α β : X → ℝ} {y : X → EuclideanSpace ℝ ι} {S : Set X}
    (hα : ContinuousOn α S) (hβ : ContinuousOn β S) (hy : ContinuousOn y S)
    (hβS : ∀ x ∈ S, β x ≠ 0) :
    ContinuousOn (fun x ↦ denoiser μ₀ (α x) (β x) (y x)) S :=
  (continuousOn_denoiser hμ₀).comp (hα.prodMk (hβ.prodMk hy)) hβS
