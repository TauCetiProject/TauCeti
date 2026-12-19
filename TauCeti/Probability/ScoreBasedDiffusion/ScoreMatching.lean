/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.ScoreMatching

/-!
# Time-integrated score matching

Let `X` have law `μ₀` on `EuclideanSpace ℝ ι` and let `Z` be a standard Gaussian vector
independent of `X`. A noising path is a pair of measurable functions `c s : T → ℝ` of time, and at
time `t` the data are observed as `Y_t = c t • X + s t • Z`. A score model is a measurable
`F : T × E → E`, and the weighted denoising objective of continuous-time score-based diffusion
integrates the denoising score-matching loss over time against a measure `ν` and a weight `w`:

`∫⁻ t, w t * ∫⁻ ‖F (t, Y_t) + (s t)⁻¹ • Z‖ₑ² ∂P ∂ν`.

At each time this loss is the explicit score-matching loss of `F (t, ·)` plus a constant of the
path and the data (`ProbabilityTheory.HasLaw.lintegral_dsm_eq_lintegral_esm_add`). Integrating in
time, the weighted denoising objective is the weighted explicit objective
`∫⁻ t, w t * ∫⁻ ‖F (t, Y_t) - ∇ log p_t (Y_t)‖ₑ² ∂P ∂ν` plus the weighted constant
`∫⁻ t, w t * (d / (s t)² - E ‖∇ log p_t (Y_t)‖²) ∂ν`, which does not depend on `F` and may be
infinite. Here `∇ log p_t` is `TauCeti.Probability.noisyScore μ₀ (c t) (s t)`, the score of the
Gaussian-smoothed density `p_t`; where `s t ≠ 0`, `p_t` is the density of the law of `Y_t`, while
at times with `s t = 0` (where `Y_t = c t • X` may have a singular law) the score is `0` by
convention. Extended integrals are used throughout, so that no integrability is needed to state the
identity. The time integral can be split because the score is jointly measurable in the signal
level, the noise level and the observation (`Measurable.noisyScore`).

The usual continuous-time objective takes `ν` the Lebesgue measure restricted to a set of times
`I`; a finite sum over a grid of times is the case of a counting measure.

## Main results

* `ProbabilityTheory.HasLaw.weighted_dsm_eq_weighted_esm_add`: the weighted denoising objective is
  the weighted explicit objective plus a constant that does not depend on the model.

## References

* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, ICLR 2021, equation (7), for the
  weighted denoising objective in continuous time.
* P. Vincent, *A connection between score matching and denoising autoencoders*, Neural Comput.
  **23** (2011), 1661–1674, for the equivalence of the explicit and denoising objectives at one
  noise level.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → EuclideanSpace ℝ ι}
  {T : Type*} [MeasurableSpace T]

/-- **Time-integrated denoising score matching.** Let `X` have law `μ₀`, let `Z` be a standard
Gaussian vector independent of `X`, both measurable, and let `Y_t = c t • X + s t • Z` for
measurable signal and noise levels `c s : T → ℝ`. For every measure `ν` of times, every almost
everywhere measurable weight `w` and every measurable score model `F`, the weighted denoising
objective `∫⁻ t, w t * ∫⁻ ‖F (t, Y_t) + (s t)⁻¹ • Z‖ₑ² ∂P ∂ν` is the weighted explicit objective
`∫⁻ t, w t * ∫⁻ ‖F (t, Y_t) - ∇ log p_t (Y_t)‖ₑ² ∂P ∂ν` plus the weighted constant
`∫⁻ t, w t * (d / (s t)² - E ‖∇ log p_t (Y_t)‖²) ∂ν`, where `d` is the dimension and
`∇ log p_t` is `TauCeti.Probability.noisyScore μ₀ (c t) (s t)`, the score of the Gaussian-smoothed
density `p_t`, which is the density of the law of `Y_t` when `s t ≠ 0`. The constant does not
depend on `F`, and its integrand is nonnegative where `s t ≠ 0` by
`TauCeti.Probability.integral_norm_noisyScore_sq_le`. Times with `s t = 0` contribute
equally to both objectives and nothing to the constant, by the conventions `0⁻¹ = 0` and
`noisyScore μ₀ c 0 = 0`. -/
theorem _root_.ProbabilityTheory.HasLaw.weighted_dsm_eq_weighted_esm_add (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (ν : Measure T) {c s : T → ℝ} (hc : Measurable c) (hs : Measurable s)
    {w : T → ℝ≥0∞} (hw : AEMeasurable w ν)
    {F : T × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : Measurable F) :
    ∫⁻ t, w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) + (s t)⁻¹ • Z ω‖ₑ ^ 2 ∂P ∂ν =
      ∫⁻ t, w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) -
        noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ₑ ^ 2 ∂P ∂ν +
      ∫⁻ t, w t * ENNReal.ofReal (Fintype.card ι / s t ^ 2 -
        ∫ ω, ‖noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ ^ 2 ∂P) ∂ν := by
  have := hZ.isProbabilityMeasure
  have : IsFiniteMeasure μ₀ := hX.isFiniteMeasure_iff.1 inferInstance
  have hesm : AEMeasurable (fun t ↦ w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) -
      noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ₑ ^ 2 ∂P) ν :=
    hw.mul (Measurable.lintegral_prod_right' (f := fun q : T × Ω ↦
      ‖F (q.1, c q.1 • X q.2 + s q.1 • Z q.2) -
        noisyScore μ₀ (c q.1) (s q.1) (c q.1 • X q.2 + s q.1 • Z q.2)‖ₑ ^ 2)
      (by fun_prop)).aemeasurable
  rw [← lintegral_add_left' hesm]
  refine lintegral_congr fun t ↦ ?_
  rw [← mul_add]
  exact congrArg (w t * ·) (hX.lintegral_dsm_eq_lintegral_esm_add (f := fun y ↦ F (t, y)) hZ
    hXZ hXm hZm (hF.comp measurable_prodMk_left))

end TauCeti.Probability
