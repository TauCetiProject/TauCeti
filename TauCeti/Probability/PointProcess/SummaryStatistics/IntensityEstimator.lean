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
import TauCeti.Data.Nat.Factorial.Basic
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

* `TauCeti.integral_intensityEstimator`: the mean of the estimator is `Λ(W)/|W|`.
* `TauCeti.variance_intensityEstimator`: its variance is `(Λ(W) + α₂(W × W) - Λ(W)²)/|W|²`.
* `TauCeti.intensityEstimator_mean_variance`: for constant intensity `λ` and second product density
  `λ² g`, the estimator has mean `λ` and variance `λ/|W| + λ²/|W|² ∫∫_{W×W} (g - 1)`.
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

namespace TauCeti

private theorem integrable_real_mass (hN : AEMeasurable N P) (hW : MeasurableSet W)
    (hfin : intensity P (fun ω ↦ (N ω : Measure S)) W ≠ ∞) :
    Integrable (fun ω ↦ ((N ω : Measure S) W).toReal) P := by
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  rw [intensity_apply hN' hW] at hfin
  exact integrable_toReal_of_lintegral_ne_top ((Measure.measurable_coe hW).comp_aemeasurable hN')
    hfin

/-- Finite intensity on a measurable window gives an integrable intensity estimator. -/
theorem integrable_intensityEstimator (hN : AEMeasurable N P) (μ : Measure S)
    (hW : MeasurableSet W) (hfin : intensity P (fun ω ↦ (N ω : Measure S)) W ≠ ∞) :
    Integrable (fun ω ↦ μ.intensityEstimator W (N ω)) P := by
  simp_rw [intensityEstimator_eq_toReal_div]
  exact (integrable_real_mass hN hW hfin).div_const _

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
  rw [integral_div, toReal_intensity_apply hN' hW hfin]

/-- **Unbiased estimation of `λ²` for a Poisson process.** For a Poisson process with intensity
`λ μ`, `λ ≥ 0`, and a measurable window with `0 < μ(W) < ∞`, the statistic `N(W)(N(W) - 1)/μ(W)²`
has mean `λ²`. -/
theorem Probability.IsPoissonPointProcess.integral_toNat_count_mul_sub_one_div_sq
    {μ : Measure S} {lam : ℝ} (hlam : 0 ≤ lam)
    (h : Probability.IsPoissonPointProcess P N (ENNReal.ofReal lam • μ)) (hW : MeasurableSet W)
    (hW0 : μ W ≠ 0) (hWf : μ W ≠ ∞) :
    ∫ ω, ((N ω).count W).toNat * (((N ω).count W).toNat - 1 : ℝ) / (μ W).toReal ^ 2 ∂P =
      lam ^ 2 := by
  have := Probability.IsPoissonRandomMeasure.isProbabilityMeasure h
  have ha : (μ W).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hW0, hWf⟩
  have hΛ : (ENNReal.ofReal lam • μ) W < ∞ := by
    simpa [smul_apply] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWf.lt_top
  -- The real count `X = N(W)` has the Poisson law of mean `λ μ(W)`, so `𝔼 X(X - 1) = (λ μ(W))²`.
  have hX := Probability.IsPoissonRandomMeasure.hasLaw_toReal h hW hΛ
  have hmem := hX.memLp_map_cast_poissonMeasure 2
  simp_rw [PointMeasure.natCast_toNat_count_eq_toReal, mul_sub_one, ← sq]
  rw [integral_div, integral_sub hmem.integrable_sq (hmem.integrable one_le_two)]
  rw [hX.integral_sq_map_cast_poissonMeasure,
    Probability.integral_of_hasLaw_map_cast_poissonMeasure hX]
  simp [ENNReal.coe_toNNReal_eq_toReal, smul_apply, hlam]
  field_simp

variable [StandardBorelSpace S] [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]

-- Exhaust the window by relatively compact pieces so the natural counts are exact.
private theorem intensity_ne_top_of_factorialMomentMeasure [IsProbabilityMeasure P]
    (hN : AEMeasurable N P) (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    intensity P (fun ω ↦ (N ω : Measure S)) W ≠ ∞ := by
  let B (k : ℕ) := W ∩ closure (compactCovering S k)
  have hB : Monotone B := fun _ _ h ↦ inter_subset_inter_right _ <|
    closure_mono (compactCovering_subset S h)
  have hU : ⋃ k, B k = W := by simp [B, ← inter_iUnion, iUnion_closure_compactCovering]
  rw [← hU, hB.measure_iUnion]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hfin₂⟩) ?_
  refine iSup_le fun k ↦ ?_
  have hK : IsCompact (closure (B k)) :=
    (isCompact_compactCovering S k).closure.of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_closure)
  have hm : MeasurableSet (B k) := hW.inter isClosed_closure.measurableSet
  have hf (ω : Ω) : (N ω : Measure S) (B k) ≠ ∞ :=
    (measure_mono subset_closure).trans_lt hK.measure_lt_top |>.ne
  have he := factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN
    (B := fun _ : Unit ↦ B k) (fun _ ↦ hm) (fun _ ↦ .of_forall hf)
    Subsingleton.pairwise (fun _ : Fin 2 ↦ ())
  simp only [PointMeasure.factorialCountMoment_const, Fintype.card_fin] at he
  refine le_trans ?_ (add_le_add_right (measure_mono
    (pi_mono fun _ _ ↦ show B k ⊆ W from inter_subset_left)) 1)
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  rw [he, intensity_apply hN' hm]
  have hone : (1 : ℝ≥0∞) = ∫⁻ _ : Ω, 1 ∂P := by simp
  rw [hone, ← lintegral_add_left measurable_const]
  refine lintegral_mono fun ω ↦ ?_
  rw [← PointMeasure.coe_count, ← (N ω).natCast_toNat_count hK]
  suffices ∀ n : ℕ, n ≤ 1 + n.descFactorial 2 by exact_mod_cast this ((N ω).count (B k)).toNat
  intro n
  cases n with
  | zero => simp
  | succ n => nlinarith [Nat.sq_eq_descFactorial_two_add (n + 1)]

private theorem real_mass_second_moment [IsProbabilityMeasure P] (hN : AEMeasurable N P)
    (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    MemLp (fun ω ↦ ((N ω : Measure S) W).toReal) 2 P ∧
      (∫ ω, ((N ω : Measure S) W).toReal ^ 2 ∂P) =
        (P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W)).toReal +
        (intensity P (fun ω ↦ (N ω : Measure S)) W).toReal := by
  have hfin := intensity_ne_top_of_factorialMomentMeasure hN hW hfin₂
  set D : Ω → ℝ≥0∞ := fun ω ↦ (((N ω).count W).toNat.descFactorial 2 : ℝ≥0∞) with hD
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  have hNW : AEMeasurable (fun ω ↦ (N ω : Measure S) W) P :=
    (Measure.measurable_coe hW).comp_aemeasurable hN'
  have hNWint : ∫⁻ ω, (N ω : Measure S) W ∂P ≠ ∞ := intensity_apply hN' hW ▸ hfin
  have hNWfin : ∀ᵐ ω ∂P, (N ω : Measure S) W ≠ ∞ :=
    (ae_lt_top' hNW hNWint).mono fun _ h ↦ h.ne
  -- The second factorial moment measure of the box `W × W` is `𝔼 N(W)(N(W) - 1)`.
  have hDint : ∫⁻ ω, D ω ∂P =
      P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) := by
    have := Measure.factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN
      (B := fun _ : Unit ↦ W) (fun _ ↦ hW) (fun _ ↦ hNWfin) (Subsingleton.pairwise)
      (fun _ : Fin 2 ↦ ())
    simpa only [PointMeasure.factorialCountMoment_const, Fintype.card_fin] using this.symm
  have hDm : AEMeasurable D P :=
    (PointMeasure.measurable_comp_toNat_count hW
      fun k ↦ (k.descFactorial 2 : ℝ≥0∞)).comp_aemeasurable hN
  have hXint := integrable_real_mass hN hW hfin
  have hDreal := integrable_toReal_of_lintegral_ne_top hDm (hDint ▸ hfin₂)
  -- Pointwise, `N(W)² = N(W)(N(W) - 1) + N(W)`.
  have hsq (ω : Ω) : ((N ω : Measure S) W).toReal ^ 2 =
      (D ω).toReal + ((N ω : Measure S) W).toReal := by
    rw [← PointMeasure.natCast_toNat_count_eq_toReal, hD, ENNReal.toReal_natCast]
    exact_mod_cast Nat.sq_eq_descFactorial_two_add ((N ω).count W).toNat
  have hmem : MemLp (fun ω ↦ ((N ω : Measure S) W).toReal) 2 P := by
    refine (memLp_two_iff_integrable_sq hXint.aestronglyMeasurable).2 ?_
    simp only [hsq]
    exact hDreal.add hXint
  refine ⟨hmem, ?_⟩
  simp only [hsq]
  rw [integral_add hDreal hXint, integral_toReal hDm (.of_forall fun _ ↦ ENNReal.natCast_lt_top _),
    hDint, ← toReal_intensity_apply hN' hW hfin]

/-- A finite second factorial moment on the window gives a square-integrable estimator. -/
theorem memLp_two_intensityEstimator [IsProbabilityMeasure P] (hN : AEMeasurable N P)
    (μ : Measure S) (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    MemLp (fun ω ↦ μ.intensityEstimator W (N ω)) 2 P := by
  simp_rw [intensityEstimator_eq_toReal_div, div_eq_mul_inv]
  exact (real_mass_second_moment hN hW hfin₂).1.mul_const _

/-- **Variance of the intensity estimator.** If the second factorial moment measure
`α₂` is finite on `W × W`, then `Var λ̂ = (Λ(W) + α₂(W × W) - Λ(W)²)/μ(W)²` in `ℝ`. -/
theorem variance_intensityEstimator [IsProbabilityMeasure P] (hN : AEMeasurable N P)
    (μ : Measure S) (hW : MeasurableSet W)
    (hfin₂ : P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W) ≠ ∞) :
    Var[fun ω ↦ intensityEstimator μ W (N ω); P] =
      ((intensity P (fun ω ↦ (N ω : Measure S)) W).toReal +
          (P.factorialMomentMeasure (fun ω ↦ (N ω : Measure S)) 2 (univ.pi fun _ ↦ W)).toReal -
          (intensity P (fun ω ↦ (N ω : Measure S)) W).toReal ^ 2) / (μ W).toReal ^ 2 := by
  obtain ⟨hmem, hsq⟩ := real_mass_second_moment hN hW hfin₂
  have hfin := intensity_ne_top_of_factorialMomentMeasure hN hW hfin₂
  simp_rw [intensityEstimator_eq_toReal_div, div_eq_mul_inv _ (μ W).toReal]
  rw [variance_mul_const, variance_eq_sub hmem]
  simp only [Pi.pow_apply, hsq]
  have hN' : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  rw [← toReal_intensity_apply hN' hW hfin]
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
  · rw [integral_intensityEstimator hN μ hW hΛfin, hΛr, mul_div_assoc, div_self ha, mul_one]
  · have hone : ∫ _ in W ×ˢ W, (1 : ℝ) ∂(μ.prod μ) = (μ W).toReal ^ 2 := by
      simp [Measure.real, Measure.prod_prod, sq]
    rw [variance_intensityEstimator hN μ hW (hα ▸ ENNReal.ofReal_ne_top), hΛr, hα,
      integral_sub hg (integrableOn_const (by simp [Measure.prod_prod, ENNReal.mul_ne_top, hWf])),
      hone, ENNReal.toReal_ofReal
        (mul_nonneg (sq_nonneg lam) (setIntegral_nonneg_of_ae_restrict hg0))]
    field_simp
    ring

end TauCeti
