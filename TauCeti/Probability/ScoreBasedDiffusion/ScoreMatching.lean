/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.ScoreMatching

/-!
# Time-integrated denoising score matching

Let `X` have law `μ₀` on `EuclideanSpace ℝ ι`, let `Z` be a standard Gaussian vector independent
of `X`, and follow a Gaussian noising path: at time `t` the data are observed as
`Y_t = c t • X + s t • Z`, with signal level `c t` and noise level `s t`. A score-based diffusion
model is trained by fitting a time-dependent field `F (t, ·)` to the score `∇ log p_t` of `Y_t`,
weighted over time by a measure `ν` and a weight `w`. Times range over any measurable space `T`:
continuous time is `T = ℝ`, and discrete time is `T = ℕ` with the counting measure. The *explicit*
objective

`∫⁻ t, w t * E ‖F (t, Y_t) - ∇ log p_t(Y_t)‖² ∂ν`

needs the unknown score, while the *denoising* objective

`∫⁻ t, w t * E ‖F (t, Y_t) + (s t)⁻¹ • Z‖² ∂ν`

only needs samples of `(t, Y_t, Z)`. At each time the two inner objectives differ by the constant
`d / (s t)² - E ‖∇ log p_t(Y_t)‖²`, which is nonnegative and does not depend on `F`
(`TauCeti.Probability.lintegral_dsm_eq_esm_add`), so the time-integrated objectives differ by its
weighted integral. All integrals are lower integrals with values in `[0, ∞]`: no integrability of
`F` is assumed, and the weighted time integral of the constant may be infinite. Integrating in
time needs the inner objectives to be measurable in `t`, which follows from the joint measurability
of the score in the signal level, the noise level and the point (`Measurable.noisyScore`).

## Main results

* `TauCeti.Probability.lintegral_time_dsm_eq_esm_add`: the time-integrated denoising objective is
  the time-integrated explicit objective plus
  `∫⁻ t, w t * ENNReal.ofReal (d / (s t)² - E ‖∇ log p_t(Y_t)‖²) ∂ν`.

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

/-- **Time-integrated denoising score matching.** Let `X` have law `μ₀`, let `Z` be a standard
Gaussian vector independent of `X`, both measurable, and let `Y_t = c t • X + s t • Z` for
measurable signal and noise levels `c` and `s`. For every almost everywhere measurable weight `w`
and every measurable field `F`, with no integrability assumed, the weighted denoising objective
`∫⁻ t, w t * E ‖F (t, Y_t) + (s t)⁻¹ • Z‖² ∂ν` is the weighted explicit objective
`∫⁻ t, w t * E ‖F (t, Y_t) - ∇ log p_t(Y_t)‖² ∂ν` plus
`∫⁻ t, w t * ENNReal.ofReal (d / (s t)² - E ‖∇ log p_t(Y_t)‖²) ∂ν`, which does not depend on `F`
and may be infinite. Here `p_t` is the density of `Y_t`, `d` is the dimension, and the inner real
number is nonnegative by `TauCeti.Probability.integral_norm_noisyScore_sq_le`. Times range over
any measurable space `T`; a set of times `I` of `ℝ` is the case `T = ℝ`, `ν = volume.restrict I`.
No positivity of the noise level is assumed: at a time with `s t = 0` both inner objectives are
`∫⁻ ‖F (t, c t • X)‖ₑ²` and the constant is `0`. -/
theorem lintegral_time_dsm_eq_esm_add (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) {T : Type*} [MeasurableSpace T] {ν : Measure T} {c s : T → ℝ}
    (hc : Measurable c) (hs : Measurable s) {w : T → ℝ≥0∞} (hw : AEMeasurable w ν)
    {F : T × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : Measurable F) :
    ∫⁻ t, w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) + (s t)⁻¹ • Z ω‖ₑ ^ 2 ∂P ∂ν =
      ∫⁻ t, w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) -
          noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ₑ ^ 2 ∂P ∂ν +
        ∫⁻ t, w t * ENNReal.ofReal (Fintype.card ι / s t ^ 2 -
          ∫ ω, ‖noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ ^ 2 ∂P) ∂ν := by
  have := hZ.isProbabilityMeasure
  have : IsProbabilityMeasure μ₀ := hX.isProbabilityMeasure_iff.1 this
  -- The explicit objective at time `t` is measurable in `t`, by Tonelli's theorem on `T × Ω` and
  -- the joint measurability of the score.
  have hesm : AEMeasurable (fun t ↦ w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) -
      noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ₑ ^ 2 ∂P) ν := by
    refine hw.mul (Measurable.lintegral_prod_right' (ν := P)
      (f := fun q : T × Ω ↦ ‖F (q.1, c q.1 • X q.2 + s q.1 • Z q.2) -
        noisyScore μ₀ (c q.1) (s q.1) (c q.1 • X q.2 + s q.1 • Z q.2)‖ₑ ^ 2) ?_).aemeasurable
    fun_prop
  rw [← lintegral_add_left' hesm]
  refine lintegral_congr fun t ↦ ?_
  rw [lintegral_dsm_eq_esm_add hX hZ hXZ hXm hZm (f := fun y ↦ F (t, y))
    (hF.comp measurable_prodMk_left), mul_add]

end TauCeti.Probability
