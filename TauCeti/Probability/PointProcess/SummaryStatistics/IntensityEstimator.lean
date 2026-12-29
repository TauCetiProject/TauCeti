/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
public import TauCeti.Probability.RandomMeasure.FactorialMoment

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# The intensity estimator of a point process

From the points of a point process `N` observed in a window `W` of finite positive reference
measure `|W| = μ(W)`, the natural estimator of a constant intensity is `λ̂ = N(W)/|W|`. If the
intensity measure is finite on `W`, its mean is the intensity of `W` divided by `|W|`, and if
the second factorial moment measure `α₂` is finite on `W × W`, its variance is
`(Λ(W) + α₂(W × W) - Λ(W)²)/|W|²`. For constant intensity `λ` and second product density
`λ² g`, the estimator is unbiased, with variance `λ/|W| + λ²/|W|² ∫∫_{W×W} (g - 1)`.

For a Poisson process the second factorial moment of `N(W)` is `Λ(W)²`, so for intensity `λ μ`
the statistic `N(W)(N(W) - 1)/|W|²` is an unbiased estimator of `λ²`.

## Main definitions

* `MeasureTheory.Measure.intensityEstimator μ W ξ`: the estimator `ξ(W)/μ(W)`, as a real number,
  with `MeasureTheory.Measure.intensityEstimator_eq_toReal_div`.

## Main results

* `AEMeasurable.integral_intensityEstimator`: the mean of the estimator is `Λ(W)/|W|`.
* `AEMeasurable.variance_intensityEstimator`: its variance is `(Λ(W) + α₂(W × W) - Λ(W)²)/|W|²`.
* `AEMeasurable.intensityEstimator_mean_variance`: for constant intensity `λ` and second product
  density `λ² g`, the estimator has mean `λ` and variance `λ/|W| + λ²/|W|² ∫∫_{W×W} (g - 1)`.
* `TauCeti.Probability.IsPoissonPointProcess.integral_toNat_count_mul_sub_one_div_sq`: for a
  Poisson process of intensity `λ μ`, `N(W)(N(W) - 1)/|W|²` is an unbiased estimator of `λ²`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, (4.11) and (4.17).
* J. Illian, A. Penttinen, H. Stoyan and D. Stoyan, *Statistical Analysis and Modelling of
  Spatial Point Patterns*, Wiley, 2008, (4.2.10)–(4.2.12), pp. 189–190.
* M. N. M. van Lieshout, *Theory of Spatial Statistics*, CRC Press, 2019, Proposition 4.1, p. 101.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

open TauCeti

variable {S Ω : Type*} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
  {P : Measure Ω} {N : Ω → PointMeasure S} {W : Set S}

namespace MeasureTheory.Measure

/-- The **intensity estimator** `λ̂ = ξ(W)/μ(W)` of a point measure `ξ` observed in a window `W`,
as a real number. It is `0` when `ξ(W)` or `μ(W)` is infinite or `μ(W) = 0`. -/
noncomputable def intensityEstimator (μ : Measure S) (W : Set S) (ξ : PointMeasure S) : ℝ :=
  ((ξ.count W).toNat : ℝ) / (μ W).toReal

/-- The intensity estimator is the natural-number count of the window, read in `ℝ`, divided by
the real reference measure of the window. -/
theorem intensityEstimator_def (μ : Measure S) (W : Set S) (ξ : PointMeasure S) :
    intensityEstimator μ W ξ = ((ξ.count W).toNat : ℝ) / (μ W).toReal :=
  (rfl)

/-- The intensity estimator is the real mass of the window divided by its real reference
measure. -/
theorem intensityEstimator_eq_toReal_div (μ : Measure S) (W : Set S) (ξ : PointMeasure S) :
    intensityEstimator μ W ξ = ((ξ : Measure S) W).toReal / (μ W).toReal := by
  rw [intensityEstimator_def, PointMeasure.natCast_toNat_count_eq_toReal]

/-- The intensity estimate on a measurable window is measurable in the configuration. -/
@[fun_prop]
theorem measurable_intensityEstimator (μ : Measure S) (hW : MeasurableSet W) :
    Measurable (μ.intensityEstimator W) :=
  PointMeasure.measurable_comp_toNat_count hW fun n ↦ (n : ℝ) / (μ W).toReal

end MeasureTheory.Measure

namespace AEMeasurable

/-- Finite intensity on a measurable window gives an integrable intensity estimator. -/
theorem integrable_intensityEstimator (hN : AEMeasurable N P) (μ : Measure S)
    (hW : MeasurableSet W) (hfin : intensity P (fun ω ↦ (N ω : Measure S)) W ≠ ∞) :
    Integrable (fun ω ↦ μ.intensityEstimator W (N ω)) P := by
  simp_rw [intensityEstimator_eq_toReal_div]
  have hN' := PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  exact (hN'.integrable_measureReal_of_intensity_ne_top hW hfin).div_const _

/-- **Mean of the intensity estimator.** If the intensity measure `Λ` of an almost everywhere
measurable point process is finite on the measurable window `W`, the estimator has mean
`Λ(W)/μ(W)` (read in `ℝ`). -/
theorem integral_intensityEstimator (hN : AEMeasurable N P) (μ : Measure S)
    (hW : MeasurableSet W) (hfin : intensity P (fun ω ↦ (N ω : Measure S)) W ≠ ∞) :
    ∫ ω, intensityEstimator μ W (N ω) ∂P =
      (intensity P (fun ω ↦ (N ω : Measure S)) W).toReal / (μ W).toReal := by
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  simp_rw [intensityEstimator_eq_toReal_div]
  rw [integral_div, hN'.toReal_intensity_apply hW hfin]

end AEMeasurable

namespace TauCeti

/-- The second factorial moment of a Poisson count equals the squared intensity
of the set. -/
theorem Probability.IsPoissonRandomMeasure.integral_toReal_mul_sub_one
    {X : Type*} [MeasurableSpace X] {M : Ω → Measure X} {Λ : Measure X} {A : Set X}
    (h : Probability.IsPoissonRandomMeasure P M Λ) (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    ∫ ω, (M ω A).toReal * ((M ω A).toReal - 1) ∂P = (Λ A).toReal ^ 2 := by
  have := h.isProbabilityMeasure
  have hX := h.hasLaw_toReal hA hfin
  have hmem := hX.memLp_map_cast_poissonMeasure 2
  simp_rw [mul_sub_one, ← sq]
  rw [integral_sub hmem.integrable_sq (hmem.integrable one_le_two),
    hX.integral_sq_map_cast_poissonMeasure,
    Probability.integral_of_hasLaw_map_cast_poissonMeasure hX]
  simp [ENNReal.coe_toNNReal_eq_toReal]

/-- **Unbiased estimation of `λ²` for a Poisson process.** For a Poisson process with intensity
`λ μ`, `λ ≥ 0`, and a measurable window with `0 < μ(W) < ∞`, the statistic `N(W)(N(W) - 1)/μ(W)²`
has mean `λ²`. -/
theorem Probability.IsPoissonPointProcess.integral_toNat_count_mul_sub_one_div_sq
    {μ : Measure S} {lam : ℝ} (hlam : 0 ≤ lam)
    (h : Probability.IsPoissonPointProcess P N (ENNReal.ofReal lam • μ)) (hW : MeasurableSet W)
    (hW0 : μ W ≠ 0) (hWf : μ W ≠ ∞) :
    ∫ ω, ((N ω).count W).toNat * (((N ω).count W).toNat - 1 : ℝ) / (μ W).toReal ^ 2 ∂P =
      lam ^ 2 := by
  have ha : (μ W).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hW0, hWf⟩
  have hΛ : (ENNReal.ofReal lam • μ) W < ∞ := by
    simpa [smul_apply] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWf.lt_top
  simp_rw [PointMeasure.natCast_toNat_count_eq_toReal]
  rw [integral_div, Probability.IsPoissonRandomMeasure.integral_toReal_mul_sub_one h hW hΛ]
  simp [smul_apply, hlam]
  field_simp

end TauCeti

namespace AEMeasurable

variable [StandardBorelSpace S] [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]

/-- A finite second factorial moment on the window gives a square-integrable estimator. -/
theorem memLp_two_intensityEstimator [IsFiniteMeasure P] (hN : AEMeasurable N P)
    (μ : Measure S) (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    MemLp (fun ω ↦ μ.intensityEstimator W (N ω)) 2 P := by
  simp_rw [intensityEstimator_eq_toReal_div, div_eq_mul_inv]
  exact (hN.memLp_two_measureReal_of_factorialMomentMeasure_ne_top hW hfin₂).mul_const _

/-- **Variance of the intensity estimator.** If the second factorial moment measure
`α₂` is finite on `W × W`, then `Var λ̂ = (Λ(W) + α₂(W × W) - Λ(W)²)/μ(W)²` in `ℝ`. -/
theorem variance_intensityEstimator [IsProbabilityMeasure P] (hN : AEMeasurable N P)
    (μ : Measure S) (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    Var[fun ω ↦ intensityEstimator μ W (N ω); P] =
      ((intensity P (fun ω ↦ (N ω : Measure S)) W).toReal +
          (P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W)).toReal -
          (intensity P (fun ω ↦ (N ω : Measure S)) W).toReal ^ 2) / (μ W).toReal ^ 2 := by
  have hmem := hN.memLp_two_measureReal_of_factorialMomentMeasure_ne_top hW hfin₂
  have hsq := hN.integral_measureReal_sq_eq_factorialMomentMeasure_add_intensity hW hfin₂
  have hfin := hN.intensity_ne_top_of_factorialMomentMeasure_ne_top hW hfin₂
  simp_rw [intensityEstimator_eq_toReal_div, div_eq_mul_inv _ (μ W).toReal]
  rw [variance_mul_const, variance_eq_sub hmem]
  simp only [Pi.pow_apply, hsq]
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  rw [← hN'.toReal_intensity_apply hW hfin]
  ring

/-- **Mean and variance of the intensity estimator.** For an almost everywhere measurable point
process with constant intensity `λ ≥ 0` with respect to a σ-finite measure `μ`, and second product
density `λ² g` with `g ≥ 0` almost everywhere on `W × W` and integrable there, in a measurable
window with `0 < μ(W) < ∞`, the estimator is unbiased, with variance
`λ/μ(W) + λ²/μ(W)² ∫∫_{W×W} (g - 1)`. -/
theorem intensityEstimator_mean_variance [IsProbabilityMeasure P] {μ : Measure S} [SigmaFinite μ]
    (hN : AEMeasurable N P) {lam : ℝ} (hlam : 0 ≤ lam)
    (hint : intensity P (fun ω ↦ (N ω : Measure S)) = ENNReal.ofReal lam • μ)
    {g : S → S → ℝ}
    (h₂ : P.IsProductDensity (fun ω ↦ (N ω : Measure S)) μ 2
      fun z ↦ ENNReal.ofReal (lam ^ 2 * g (z 0) (z 1)))
    (hW : MeasurableSet W) (hW0 : μ W ≠ 0) (hWf : μ W ≠ ∞)
    (hg0 : ∀ᵐ z ∂(μ.prod μ).restrict (W ×ˢ W), 0 ≤ g z.1 z.2)
    (hg : IntegrableOn (fun z : S × S ↦ g z.1 z.2) (W ×ˢ W) (μ.prod μ)) :
    ∫ ω, intensityEstimator μ W (N ω) ∂P = lam ∧
      Var[fun ω ↦ intensityEstimator μ W (N ω); P] =
        lam / (μ W).toReal +
          lam ^ 2 / (μ W).toReal ^ 2 * ∫ z in W ×ˢ W, (g z.1 z.2 - 1) ∂(μ.prod μ) := by
  have ha : (μ W).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hW0, hWf⟩
  have hΛ : intensity P (fun ω ↦ (N ω : Measure S)) W = ENNReal.ofReal lam * μ W := by
    rw [hint, smul_apply, smul_eq_mul]
  have hΛfin : intensity P (fun ω ↦ (N ω : Measure S)) W ≠ ∞ :=
    hΛ ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWf
  have hΛr : (intensity P (fun ω ↦ (N ω : Measure S)) W).toReal = lam * (μ W).toReal := by
    rw [hΛ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam]
  -- The second factorial moment measure of `W × W` is `λ² ∫∫_{W×W} g`.
  have hα : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) =
      ENNReal.ofReal (lam ^ 2 * ∫ z in W ×ˢ W, g z.1 z.2 ∂(μ.prod μ)) := by
    rw [h₂.factorialMomentMeasure_apply (.univ_pi fun _ ↦ hW), ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hg.const_mul _)
        (hg0.mono fun z hz ↦ mul_nonneg (sq_nonneg lam) hz)]
    rw [Measure.restrict_pi_pi, ← Measure.prod_restrict]
    exact (measurePreserving_finTwoArrow (μ.restrict W)).lintegral_comp_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding
        (fun z : S × S ↦ ENNReal.ofReal (lam ^ 2 * g z.1 z.2))
  refine ⟨?_, ?_⟩
  · rw [hN.integral_intensityEstimator μ hW hΛfin, hΛr, mul_div_assoc, div_self ha, mul_one]
  · have hone : ∫ _ in W ×ˢ W, (1 : ℝ) ∂(μ.prod μ) = (μ W).toReal ^ 2 := by
      simp [Measure.real, Measure.prod_prod, sq]
    rw [hN.variance_intensityEstimator μ hW (hα ▸ ENNReal.ofReal_ne_top), hΛr, hα,
      integral_sub hg (integrableOn_const (by simp [Measure.prod_prod, ENNReal.mul_ne_top, hWf])),
      hone, ENNReal.toReal_ofReal
        (mul_nonneg (sq_nonneg lam) (setIntegral_nonneg_of_ae_restrict hg0))]
    field_simp
    ring

end AEMeasurable
