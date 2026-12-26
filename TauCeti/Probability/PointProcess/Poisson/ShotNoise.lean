/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Intensity
public import TauCeti.Probability.RandomMeasure.ShotNoise
public import TauCeti.Probability.RandomField.Stationary
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.GaussianLimit
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Marked Poisson shot noise

For a Poisson random measure of intensity `r • volume.prod ν` and a response `g` integrable
against `volume.prod ν`, the signal is integrable at each time
(`IsPoissonRandomMeasure.integrable_markedShotNoise`). Its mean is `r` times the integral
of `g` against `volume.prod ν` (`IsPoissonRandomMeasure.integral_markedShotNoise`).
When `ν` is a probability measure, `r` is the arrival rate and `ν` is the mark law.

For the same intensity and a strongly measurable response in a real normed space with its
Borel σ-algebra, the path map is measurable and its law is invariant under time shifts
(`IsPoissonRandomMeasure.map_markedShotNoise_shift`). For a measurable real-valued response,
this gives strict stationarity in the sense of
`TauCeti.IsStrictlyStationary` (`IsPoissonRandomMeasure.isStrictlyStationary_markedShotNoise`).
No integrability assumption is needed. The Bochner integral is zero by convention
whenever the integrand is not integrable against the realization.

As the rate `r` tends to infinity, for a real response `g` integrable and square integrable
against `volume.prod ν`, the finite-dimensional characteristic functions of the standardised
signal `(X t - r ∫ g) / √r` converge to those of the centred Gaussian process with covariance
`(s, t) ↦ ∫ g (a, m) g (a + (t - s), m)`
(`IsPoissonRandomMeasure.tendsto_integral_cexp_standardized_markedShotNoise`).

## References

* N. Campbell, *The study of discontinuous phenomena*, Proc. Cambridge Philos. Soc. 15
  (1909), 117–136.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Proposition 2.7,
  equation (15.20), Example 15.14 and Exercise 15.10 (stationarity of finite-dimensional laws).
-/

public section

open Filter MeasureTheory Complex
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × E)}
  {ν : Measure E} {r : ℝ≥0} {g : ℝ × E → F}

/-- A response integrable against `volume.prod ν` gives integrable Poisson shot noise at
every time, including at rate zero. -/
theorem IsPoissonRandomMeasure.integrable_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    Integrable (markedShotNoise g N t) P :=
  h.measurable.aemeasurable.integrable_markedShotNoise h.intensity_eq hg t

/-- Campbell's formula for marked Poisson shot noise with a response integrable against
`volume.prod ν`. The mean is the integral of the response against the intensity,
independent of the observation time. -/
theorem IsPoissonRandomMeasure.integral_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : Integrable g (volume.prod ν)) (t : ℝ) :
    ∫ ω, markedShotNoise g N t ω ∂P = r • ∫ p, g p ∂(volume.prod ν) :=
  h.measurable.aemeasurable.integral_markedShotNoise h.intensity_eq hg t

/-- For Poisson intensity `r • volume.prod ν` and a strongly measurable response in a real
normed space with its Borel σ-algebra, the path map is measurable for the product σ-algebra
and every time shift preserves its law. -/
theorem IsPoissonRandomMeasure.map_markedShotNoise_shift [MeasurableSpace F] [BorelSpace F]
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν))
    (hg : StronglyMeasurable g) (s : ℝ) :
    Measurable (fun ω t ↦ markedShotNoise g N t ω) ∧
      P.map (fun ω t ↦ markedShotNoise g N (t + s) ω) =
        P.map (fun ω t ↦ markedShotNoise g N t ω) := by
  refine ⟨h.measurable.markedShotNoise_path hg, ?_⟩
  have hT :=
    ((measurePreserving_sub_right volume s).prodMap_of_sfinite_imp (.id ν) id).smul_measure r
  have hN := h.map hT.measurable
  rw [hT.map_eq] at hN
  simp only [← markedShotNoise_map_sub_right g N s]
  simpa only [Function.comp_def, markedShotNoise_def, id_eq] using
    ((hN.identDistrib h).comp (measurable_id.markedShotNoise_path hg)).map_eq

/-- For Poisson intensity `r • volume.prod ν` and a measurable real response, every
finite-dimensional law of the shot noise is invariant under time shifts. -/
theorem IsPoissonRandomMeasure.isStrictlyStationary_markedShotNoise
    (h : IsPoissonRandomMeasure P N (r • volume.prod ν)) {g : ℝ × E → ℝ}
    (hg : Measurable g) : IsStrictlyStationary (markedShotNoise g N) P := by
  let := h.isProbabilityMeasure
  have hm := h.measurable.markedShotNoise_path hg.stronglyMeasurable
  exact (isStrictlyStationary_iff_map_add hm.aemeasurable).mpr fun s ↦
    (h.map_markedShotNoise_shift hg.stronglyMeasurable s).2

section GaussianLimit

variable {κ : Type*} [Fintype κ] {g : ℝ × E → ℝ}

/-- Reflecting time about `t` preserves the product of Lebesgue measure and any mark measure. -/
private theorem measurePreserving_sub_left_mark (ν : Measure E) (t : ℝ) :
    MeasurePreserving (fun p : ℝ × E ↦ (t - p.1, p.2)) (volume.prod ν) (volume.prod ν) :=
  (volume.measurePreserving_sub_left t).prodMap_of_sfinite_imp (.id ν) id

/-- The square of a linear combination of reflected translates of `g` integrates to the quadratic
form of the covariance `(s, t) ↦ ∫ g (a, m) g (a + (t - s), m)`. -/
private theorem integral_sq_sum_mul_reflected (hg : MemLp g 2 (volume.prod ν)) (t u : κ → ℝ) :
    ∫ p, (∑ j, u j * g (t j - p.1, p.2)) ^ 2 ∂(volume.prod ν) =
      ∑ j, ∑ k, u j * u k * ∫ p, g p * g (p.1 + (t k - t j), p.2) ∂(volume.prod ν) := by
  have hmem (j : κ) : MemLp (fun p : ℝ × E ↦ g (t j - p.1, p.2)) 2 (volume.prod ν) :=
    hg.comp_measurePreserving (measurePreserving_sub_left_mark ν (t j))
  have hint (j k : κ) : Integrable (fun p : ℝ × E ↦
      u j * u k * (g (t j - p.1, p.2) * g (t k - p.1, p.2))) (volume.prod ν) :=
    ((hmem j).integrable_mul (hmem k)).const_mul _
  have hcov (j k : κ) : ∫ p, g (t j - p.1, p.2) * g (t k - p.1, p.2) ∂(volume.prod ν) =
      ∫ p, g p * g (p.1 + (t k - t j), p.2) ∂(volume.prod ν) := by
    have hshift : MeasurePreserving (fun p : ℝ × E ↦ (p.1 + (t k - t j), p.2))
        (volume.prod ν) (volume.prod ν) :=
      (measurePreserving_add_right volume (t k - t j)).prodMap_of_sfinite_imp (.id ν) id
    have := (measurePreserving_sub_left_mark ν (t j)).hasLaw.integral_comp
      (hg.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_measurePreserving hshift))
    simpa only [Function.comp_def, Pi.mul_apply, sub_add_sub_cancel', sub_add_sub_comm] using this
  calc ∫ p, (∑ j, u j * g (t j - p.1, p.2)) ^ 2 ∂(volume.prod ν)
      = ∫ p, ∑ j, ∑ k, u j * u k * (g (t j - p.1, p.2) * g (t k - p.1, p.2)) ∂(volume.prod ν) := by
        congr with p
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j, ∑ k, u j * u k * ∫ p, g p * g (p.1 + (t k - t j), p.2) ∂(volume.prod ν) := by
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦ hint j k]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hcov]

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {N : ∀ i, Ω i → Measure (ℝ × E)} {r : ι → ℝ≥0}

/-- **The Gaussian limit of shot noise at high density.** Along rates `r i → ∞`, for a response
`g` integrable and square integrable against `volume.prod ν`, the characteristic functions of the
standardised shot noise `(X t - r i * ∫ g) / √(r i)` at finitely many times converge to those of
the centred Gaussian process with covariance `(s, t) ↦ ∫ g (a, m) g (a + (t - s), m)`. -/
theorem IsPoissonRandomMeasure.tendsto_integral_cexp_standardized_markedShotNoise
    (h : ∀ i, IsPoissonRandomMeasure (P i) (N i) (r i • volume.prod ν))
    (hr : Tendsto r l atTop) (hg : Integrable g (volume.prod ν)) (hg₂ : MemLp g 2 (volume.prod ν))
    (t u : κ → ℝ) :
    Tendsto (fun i ↦ ∫ ω, cexp (I * (∑ j, u j * ((markedShotNoise g (N i) (t j) ω -
        r i * ∫ p, g p ∂(volume.prod ν)) / √(r i)) : ℝ)) ∂P i) l
      (𝓝 (cexp (-(∑ j, ∑ k, u j * u k *
        ∫ p, g p * g (p.1 + (t k - t j), p.2) ∂(volume.prod ν) : ℝ) / 2))) := by
  have hT (j : κ) := measurePreserving_sub_left_mark ν (t j)
  have hint (j : κ) : Integrable (fun p : ℝ × E ↦ g (t j - p.1, p.2)) (volume.prod ν) :=
    (hT j).integrable_comp_of_integrable hg
  have hmean : ∫ p, ∑ j, u j * g (t j - p.1, p.2) ∂(volume.prod ν) =
      ∑ j, u j * ∫ p, g p ∂(volume.prod ν) := by
    rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul (u j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    exact congrArg (u j * ·) ((hT j).hasLaw.integral_comp hg.1)
  have key := IsPoissonRandomMeasure.tendsto_integral_cexp_standardized h hr
    (integrable_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul (u j))
    (memLp_finsetSum Finset.univ fun j _ ↦
      (hg₂.comp_measurePreserving (hT j)).const_mul (u j))
  rw [integral_sq_sum_mul_reflected hg₂] at key
  refine key.congr fun i ↦ integral_congr_ae ?_
  -- Almost surely every translate is integrable, so the linear combination passes inside.
  filter_upwards [ae_all_iff.mpr fun j ↦
    (h i).ae_integrable ((hint j).smul_measure_nnreal (c := r i))] with ω hω
  congr 3
  rw [integral_finsetSum _ fun j _ ↦ (hω j).const_mul (u j), hmean]
  simp only [markedShotNoise_def, integral_const_mul, mul_div_assoc', mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.mul_sum, mul_left_comm]

end GaussianLimit

end TauCeti.Probability
