/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.ShotNoise.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.PointProcess.Poisson.Covariance
import TauCeti.Probability.PointProcess.Poisson.ShotNoise.Basic

/-!
# The covariance of marked Poisson shot noise

Let `N` be a Poisson random measure of intensity `r • volume.prod ν` on `ℝ × E`, and let `g` be a
response integrable and square integrable against `volume.prod ν`. The marked shot noise
`X t = ∫ g (t - s, m) N(ds, dm)` is square integrable at each time
(`IsPoissonRandomMeasure.memLp_two_markedShotNoise`), and its autocovariance at lag `τ` is

`Cov (X t, X (t + τ)) = r * ∫ g (s, m) g (s + τ, m) ∂(volume.prod ν)`

(`IsPoissonRandomMeasure.covariance_markedShotNoise`), independent of `t`. In particular the
variance is `r * ∫ g²` (`IsPoissonRandomMeasure.variance_markedShotNoise`). When `ν` is a
probability measure, `r` is the arrival rate and `ν` the mark law. The mark measure is arbitrary
and the rate zero is allowed.

The Bochner integral against a realization is zero when the response is not integrable against it,
so the integrability of `g` cannot be dropped from the covariance formula: for `r > 0` and a unit
point mass `ν`, the square integrable response `(s, m) ↦ 1 / (1 + |s|)` is almost surely not
integrable against `N`, so its shot noise is almost surely zero, while `r * ∫ g² = 2 * r`.

For a separable response `(s, m) ↦ k s * a m`, a time profile `k` scaled by the amplitude `a m`
carried by the mark, the mean and the covariance factor into a time integral and a mark integral
(`IsPoissonRandomMeasure.integral_markedShotNoise_mul_prod` and
`IsPoissonRandomMeasure.covariance_markedShotNoise_mul_prod`). For real marks with the identity
amplitude and a mark law with finite second moment, the mean is `r * 𝔼[M] * ∫ k` and the
covariance at lag `τ` is `r * 𝔼[M²] * ∫ k s * k (s + τ) ds`.

## References

* N. Campbell, *The study of discontinuous phenomena*, Proc. Cambridge Philos. Soc. 15
  (1909), 117–136.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Lemma 12.2 and Proposition 15.13.
* For a general Poisson field with measurable kernel slices and a σ-finite intensity, see
  `memLp_two_shotNoise` and `covariance_shotNoise` in
  `PaperLib/Probability/StochasticGeometry/MarkedThinning.lean` of `google-deepmind/formal-papers`.
-/
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  {N : Ω → Measure (ℝ × E)} {ν : Measure E} {r : ℝ≥0}

/-- A response integrable and square integrable against `volume.prod ν` gives square integrable
Poisson shot noise at every time, including at rate zero. The response may take values in any real
normed space. -/
theorem IsPoissonRandomMeasure.memLp_two_markedShotNoise {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : IsPoissonRandomMeasure P N (r • volume.prod ν)) {g : ℝ × E → F}
    (hg₁ : Integrable g (volume.prod ν)) (hg₂ : MemLp g 2 (volume.prod ν)) (t : ℝ) :
    MemLp (markedShotNoise g N t) 2 P := by
  have hT := measurePreserving_sub_left_mark ν t
  rw [markedShotNoise_def]
  exact h.memLp_two_integral (hT.integrable_comp_of_integrable hg₁).smul_measure_nnreal
    (hg₂.comp_measurePreserving hT).smul_measure_nnreal

variable {g : ℝ × E → ℝ}

/-- **Campbell's theorem for the covariance of shot noise.** For a Poisson random measure of
intensity `r • volume.prod ν` and a real response `g` integrable and square integrable against
`volume.prod ν`, the covariance of the shot noise at the times `t` and `t + τ` is `r` times the
integral of `g (s, m) g (s + τ, m)` against `volume.prod ν`. It does not depend on `t`. -/
theorem IsPoissonRandomMeasure.covariance_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg₁ : Integrable g (volume.prod ν)) (hg₂ : MemLp g 2 (volume.prod ν)) (t τ : ℝ) :
    cov[markedShotNoise g N t, markedShotNoise g N (t + τ); P] =
      r * ∫ p, g p * g (p.1 + τ, p.2) ∂(volume.prod ν) := by
  have hT (s : ℝ) := measurePreserving_sub_left_mark ν s
  have hcov := h.covariance_integral
    ((hT t).integrable_comp_of_integrable hg₁).smul_measure_nnreal
    (hg₂.comp_measurePreserving (hT t)).smul_measure_nnreal
    ((hT (t + τ)).integrable_comp_of_integrable hg₁).smul_measure_nnreal
    (hg₂.comp_measurePreserving (hT (t + τ))).smul_measure_nnreal
  simp only [Function.comp_def] at hcov
  rw [integral_smul_nnreal_measure, integral_sub_left_mark_mul_sub_left_mark,
    add_sub_cancel_left, NNReal.smul_def, smul_eq_mul] at hcov
  simpa only [markedShotNoise_def] using hcov

/-- **The variance of shot noise.** For a Poisson random measure of intensity `r • volume.prod ν`
and a real response `g` integrable and square integrable against `volume.prod ν`, the variance of
the shot noise at every time is `r` times the integral of `g ^ 2` against `volume.prod ν`. -/
theorem IsPoissonRandomMeasure.variance_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg₁ : Integrable g (volume.prod ν)) (hg₂ : MemLp g 2 (volume.prod ν)) (t : ℝ) :
    Var[markedShotNoise g N t; P] = r * ∫ p, g p ^ 2 ∂(volume.prod ν) := by
  have hX := (h.memLp_two_markedShotNoise hg₁ hg₂ t).aestronglyMeasurable.aemeasurable
  have hcov := h.covariance_markedShotNoise hg₁ hg₂ t 0
  simp only [add_zero, Prod.mk.eta] at hcov
  rw [← covariance_self hX, hcov]
  simp only [sq]

section RandomAmplitude

variable [SFinite ν] {k : ℝ → ℝ} {a : E → ℝ}

/-- **The mean of shot noise with random amplitudes.** For the response `(s, m) ↦ k s * a m`, a
time profile `k` scaled by the amplitude `a m` of the mark, with `k` integrable and `a` integrable
against an s-finite `ν`, the mean of the shot noise at every time is `r * (∫ k) * ∫ a dν`. -/
theorem IsPoissonRandomMeasure.integral_markedShotNoise_mul_prod
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν)) (hk : Integrable k) (ha : Integrable a ν)
    (t : ℝ) :
    ∫ ω, markedShotNoise (fun p ↦ k p.1 * a p.2) N t ω ∂P = r * ((∫ s, k s) * ∫ m, a m ∂ν) := by
  rw [h.integral_markedShotNoise (hk.mul_prod ha) t, integral_prod_mul, NNReal.smul_def,
    smul_eq_mul]

/-- **The covariance of shot noise with random amplitudes.** For the response
`(s, m) ↦ k s * a m`, with `k` integrable and square integrable and `a` integrable and square
integrable against an s-finite `ν`, the covariance of the shot noise at the times `t` and `t + τ` is
`r * (∫ k s * k (s + τ) ds) * ∫ a² dν`. -/
theorem IsPoissonRandomMeasure.covariance_markedShotNoise_mul_prod
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν)) (hk₁ : Integrable k) (hk₂ : MemLp k 2)
    (ha₁ : Integrable a ν) (ha₂ : MemLp a 2 ν) (t τ : ℝ) :
    cov[markedShotNoise (fun p ↦ k p.1 * a p.2) N t,
        markedShotNoise (fun p ↦ k p.1 * a p.2) N (t + τ); P] =
      r * ((∫ s, k s * k (s + τ)) * ∫ m, a m ^ 2 ∂ν) := by
  rw [h.covariance_markedShotNoise (hk₁.mul_prod ha₁) (hk₂.mul_prod ha₂), ← integral_prod_mul]
  congr with p
  ring

end RandomAmplitude

end TauCeti.Probability
