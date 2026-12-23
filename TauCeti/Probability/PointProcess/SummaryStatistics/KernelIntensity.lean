/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.Probability.RandomMeasure.Intensity

/-!
# The edge-corrected kernel estimator of an intensity function

Let a point process `N` on `ℝᵈ`, or on any space with a measurable subtraction and a reference
measure `μ`, have the intensity function `ρ`. From the points observed in a window `W`, the kernel
estimator with kernel `k ≥ 0` estimates `ρ(x)` by the sum over the observed points `y` of
`k(x - y) / c_W(y)`. The edge correction `c_W(y) = ∫_W k(z - y) dμ(z)` is the mass that the kernel
centred at `y` leaves in the window.

If `0 < c_W < ∞` on `W`, the estimate integrates over `W` to the number of observed points, for
every configuration. Its mean integral is therefore the mean number of points in `W`, which is
`∫_W ρ`: the estimator is unbiased on the window. The estimator is defined here for an arbitrary
measure `ν` in place of the counting measure of the points, and the theorems hold for random
measures.

## Main definitions

* `TauCeti.kernelIntensityEstimator μ W k ν x`: the estimator at `x`, for the observed measure `ν`.

## Main results

* `TauCeti.kernelIntensityEstimator_sum_dirac`: the estimator of a family of points is the sum of
  `k(x - y) / c_W(y)` over the points `y` in `W`.
* `TauCeti.setLIntegral_kernelIntensityEstimator`: the estimator integrates over `W` to `ν W`.
* `TauCeti.lintegral_kernelIntensityEstimator_eq_intensity`: its mean integral over `W` is the
  intensity of `W`.
* `TauCeti.lintegral_kernelIntensityEstimator`: if the intensity has the density `ρ`, this is
  `∫_W ρ`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, (4.12) and Lemma 4.1.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti

variable {G : Type*} [MeasurableSpace G] [Sub G]

/-- The **edge-corrected kernel estimator** of an intensity function, with window `W`, kernel `k`
and reference measure `μ`: `∫_W k(x - y) / c_W(y) dν(y)`, where `c_W(y) = ∫_W k(z - y) dμ(z)`. For
the counting measure `ν` of a set of points, this is the sum over the points `y` in `W`. -/
noncomputable def kernelIntensityEstimator (μ : Measure G) (W : Set G) (k : G → ℝ≥0∞)
    (ν : Measure G) (x : G) : ℝ≥0∞ :=
  ∫⁻ y in W, k (x - y) / ∫⁻ z in W, k (z - y) ∂μ ∂ν

/-- The kernel estimator as its defining integral. -/
theorem kernelIntensityEstimator_def (μ : Measure G) (W : Set G) (k : G → ℝ≥0∞)
    (ν : Measure G) (x : G) :
    kernelIntensityEstimator μ W k ν x = ∫⁻ y in W, k (x - y) / ∫⁻ z in W, k (z - y) ∂μ ∂ν :=
  (rfl)

variable [MeasurableSub₂ G] {μ : Measure G} [SFinite μ] {W : Set G} {k : G → ℝ≥0∞}

/-- The edge correction `c_W(y)` is a measurable function of `y`. -/
private theorem measurable_lintegral_sub (hk : Measurable k) :
    Measurable fun y ↦ ∫⁻ z in W, k (z - y) ∂μ :=
  (hk.comp (measurable_snd.sub measurable_fst)).lintegral_prod_right'

/-- The summand `k(x - y) / c_W(y)` of the kernel estimator is jointly measurable in `(x, y)`. -/
private theorem measurable_div_lintegral (hk : Measurable k) :
    Measurable fun p : G × G ↦ k (p.1 - p.2) / ∫⁻ z in W, k (z - p.2) ∂μ :=
  (hk.comp measurable_sub).div ((measurable_lintegral_sub hk).comp measurable_snd)

/-- The kernel estimator is a measurable function of the point. -/
@[fun_prop]
theorem measurable_kernelIntensityEstimator {ν : Measure G} [SFinite ν] (hk : Measurable k) :
    Measurable (kernelIntensityEstimator μ W k ν) :=
  (measurable_div_lintegral hk).lintegral_prod_right'

/-- The kernel estimator of a family of points is the sum of `k(x - y) / c_W(y)` over the points `y`
in the window. -/
theorem kernelIntensityEstimator_sum_dirac {ι : Type*} (hW : MeasurableSet W) (hk : Measurable k)
    (y : ι → G) (x : G) :
    kernelIntensityEstimator μ W k (Measure.sum fun i ↦ Measure.dirac (y i)) x =
      ∑' i, W.indicator (fun y ↦ k (x - y) / ∫⁻ z in W, k (z - y) ∂μ) (y i) := by
  have hm : Measurable fun y ↦ k (x - y) / ∫⁻ z in W, k (z - y) ∂μ :=
    (measurable_div_lintegral hk).comp measurable_prodMk_left
  rw [kernelIntensityEstimator_def, ← lintegral_indicator hW, lintegral_sum_measure]
  exact tsum_congr fun i ↦ lintegral_dirac' _ (hm.indicator hW)

/-- If the edge correction is positive and finite on the window, the kernel estimator integrates
over the window to the mass `ν W`: for a configuration of points, to the number of points
observed. -/
theorem setLIntegral_kernelIntensityEstimator {ν : Measure G} [SFinite ν] (hk : Measurable k)
    (hc : ∀ y ∈ W, 0 < ∫⁻ z in W, k (z - y) ∂μ ∧ ∫⁻ z in W, k (z - y) ∂μ < ∞) :
    ∫⁻ x in W, kernelIntensityEstimator μ W k ν x ∂μ = ν W := by
  simp only [kernelIntensityEstimator_def]
  rw [lintegral_lintegral_swap (measurable_div_lintegral hk).aemeasurable, ← setLIntegral_one]
  have hm := measurable_lintegral_sub (μ := μ) (W := W) hk
  refine lintegral_congr_ae (((ae_restrict_iff ((measurableSet_lt measurable_const hm).inter
    (measurableSet_lt hm measurable_const))).mpr (ae_of_all _ hc)).mono fun y hy ↦ ?_)
  have hky : Measurable fun x ↦ k (x - y) := hk.comp (measurable_id.sub_const y)
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hky, ENNReal.mul_inv_cancel hy.1.ne' hy.2.ne]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure G}

/-- The mean of the integral over the window of the kernel estimator of a random measure is the
intensity of the window. -/
theorem lintegral_kernelIntensityEstimator_eq_intensity (hN : AEMeasurable N P)
    (hs : ∀ᵐ ω ∂P, SFinite (N ω)) (hW : MeasurableSet W) (hk : Measurable k)
    (hc : ∀ y ∈ W, 0 < ∫⁻ z in W, k (z - y) ∂μ ∧ ∫⁻ z in W, k (z - y) ∂μ < ∞) :
    ∫⁻ ω, (∫⁻ x in W, kernelIntensityEstimator μ W k (N ω) x ∂μ) ∂P = intensity P N W := by
  rw [intensity_apply hN hW]
  refine lintegral_congr_ae (hs.mono fun ω _ ↦ ?_)
  exact setLIntegral_kernelIntensityEstimator hk hc

/-- **The kernel estimator is unbiased on the window** (Møller–Waagepetersen, Lemma 4.1): if the
intensity has the density `ρ` with respect to `μ` and the edge correction is positive and finite on
the window, the mean of the integral of the estimator over the window is the integral of `ρ`. -/
theorem lintegral_kernelIntensityEstimator (hN : AEMeasurable N P)
    (hs : ∀ᵐ ω ∂P, SFinite (N ω)) {ρ : G → ℝ≥0∞} (hint : intensity P N = μ.withDensity ρ)
    (hW : MeasurableSet W) (hk : Measurable k)
    (hc : ∀ y ∈ W, 0 < ∫⁻ z in W, k (z - y) ∂μ ∧ ∫⁻ z in W, k (z - y) ∂μ < ∞) :
    ∫⁻ ω, (∫⁻ x in W, kernelIntensityEstimator μ W k (N ω) x ∂μ) ∂P = ∫⁻ x in W, ρ x ∂μ := by
  rw [lintegral_kernelIntensityEstimator_eq_intensity hN hs hW hk hc, hint, withDensity_apply _ hW]

end TauCeti
