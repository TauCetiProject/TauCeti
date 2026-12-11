/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Capacity
public import TauCeti.Probability.Distributions.Arcsine.LogPotential
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The logarithmic capacity of an interval

The arcsine law is the equilibrium measure of `[0, 1]` in the sense of logarithmic capacity:
every probability measure carried by `[0, 1]` has logarithmic energy
`I(μ) = ∫∫ log (1 / |x - y|) dμ(x) dμ(y)` at least `log 4`, and the arcsine law is the only one
with energy exactly `log 4`. Consequently the unit interval has logarithmic capacity
`exp (-log 4) = 1 / 4`, and by scaling the interval `[a, b]` has capacity `(b - a) / 4`, so that
`[-2, 2]`, the support of the standard semicircle law, has capacity `1`.

The energy here is the extended-real `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. It is
`+∞` for a measure with an atom, and also for a measure carried by `[0, 1]` whose logarithmic
kernel is not integrable, since the kernel `log (1 / |x - y|)` is nonnegative on the unit square.
For an atomless measure on the real line with integrable kernel it is `-∫∫ log |x - y|`, so the
extremal property of the arcsine law in `TauCeti.Probability.Distributions.Arcsine.LogPotential`
applies.

## Main results

* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_neg_integral_log_abs_sub`: on the real
  line, the energy of an atomless measure with integrable kernel is `-∫∫ log |x - y|`.
* `MeasureTheory.ProbabilityMeasure.log_four_le_logarithmicEnergy`: every probability measure
  carried by `[0, 1]` has energy at least `log 4`.
* `MeasureTheory.ProbabilityMeasure.logarithmicEnergy_eq_log_four_iff`: among them, only the
  arcsine law has energy `log 4`.
* `TauCeti.logarithmicCapacity_Icc_zero_one`: the unit interval has capacity `1 / 4`.
* `TauCeti.exp_neg_logarithmicEnergy_eq_logarithmicCapacity_Icc_zero_one_iff`: the arcsine law is
  the unique equilibrium measure of `[0, 1]`.
* `TauCeti.logarithmicCapacity_Icc`: the interval `[a, b]` has capacity `(b - a) / 4`.
* `TauCeti.logarithmicCapacity_Icc_neg_two_two`: the interval `[-2, 2]` has capacity `1`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.6,
  the definition of capacity before Lemma 2.6.2.
* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995, §5.3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

open TauCeti.Probability

/-- On the real line, the logarithmic energy of an atomless probability measure whose logarithmic
kernel is integrable is `-∫∫ log |x - y|`. -/
theorem logarithmicEnergy_eq_neg_integral_log_abs_sub (μ : ProbabilityMeasure ℝ)
    [NullSingletonClass μ.toMeasure]
    (hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure)) :
    μ.logarithmicEnergy =
      ((-∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod μ.toMeasure : ℝ) : EReal) := by
  have hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, dist z.1 z.2 ≠ 0 := by
    rw [toMeasure_prod]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.prod_graph_eq_zero measurable_id)]
      with z hz
    exact dist_ne_zero.mpr fun h ↦ hz h.symm
  rw [μ.logarithmicEnergy_eq_integral (by simpa only [toMeasure_prod, Real.dist_eq] using hint) hne,
    toMeasure_prod, integral_neg]
  simp only [Real.dist_eq]

/-- A probability measure carried by `[0, 1]` whose logarithmic kernel is not integrable has
infinite logarithmic energy: the kernel `log (1 / |x - y|)` is nonnegative on the unit square. -/
private theorem logarithmicEnergy_eq_top_of_not_integrable {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1)
    (hint : ¬Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure)) :
    μ.logarithmicEnergy = ⊤ := by
  have hpair : ∀ᵐ z ∂μ.toMeasure.prod μ.toMeasure, z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hμ)
  have hle : ∀ᵐ z ∂μ.toMeasure.prod μ.toMeasure, |z.1 - z.2| ≤ 1 :=
    hpair.mono fun z hz ↦ abs_sub_le_iff.mpr
      ⟨by linarith [hz.1.2, hz.2.1], by linarith [hz.1.1, hz.2.2]⟩
  have h0 : ∀ᵐ z ∂(μ.prod μ).toMeasure, ((0 : ℝ) : EReal) ≤ -ENNReal.log (edist z.1 z.2) := by
    rw [toMeasure_prod]
    filter_upwards [hle] with z hz
    rw [EReal.coe_zero, EReal.neg_nonneg, ENNReal.log_le_zero_iff, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_one.mpr hz
  have hnonneg : 0 ≤ᵐ[μ.toMeasure.prod μ.toMeasure] fun z : ℝ × ℝ ↦ -Real.log |z.1 - z.2| :=
    hle.mono fun z hz ↦ neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) hz)
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ -Real.log |z.1 - z.2|)
      (μ.toMeasure.prod μ.toMeasure) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦ -Real.log |z.1 - z.2|).aestronglyMeasurable
  have htop : ∫⁻ z, ENNReal.ofReal (-Real.log |z.1 - z.2|) ∂μ.toMeasure.prod μ.toMeasure = ∞ := by
    by_contra h
    exact hint (by simpa only [Pi.neg_def, neg_neg] using
      ((lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).mp h).neg)
  -- The truncated kernel dominates `-log |x - y|`, with equality off the diagonal, where it is
  -- `+∞`.
  have hker (z : ℝ × ℝ) : ENNReal.ofReal (-Real.log |z.1 - z.2|) ≤
      (-ENNReal.log (edist z.1 z.2) - ((0 : ℝ) : EReal)).toENNReal := by
    rw [EReal.coe_zero, sub_zero]
    rcases eq_or_ne z.1 z.2 with hz | hz
    · simp [hz]
    rw [edist_dist, Real.dist_eq, ENNReal.log_ofReal_of_pos (abs_pos.mpr (sub_ne_zero.mpr hz)),
      ← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [μ.logarithmicEnergy_eq_lintegral_sub_add h0, toMeasure_prod,
    top_unique (htop.symm.le.trans (lintegral_mono hker)), EReal.coe_ennreal_top,
    EReal.top_add_coe]

/-- A probability measure carried by `[0, 1]` with finite logarithmic energy is atomless, its
logarithmic kernel is integrable, and its energy is `-∫∫ log |x - y|`. -/
private theorem logarithmicEnergy_eq_neg_integral_of_ne_top {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1) (h : μ.logarithmicEnergy ≠ ⊤) :
    NullSingletonClass μ.toMeasure ∧
      Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure) ∧
      μ.logarithmicEnergy =
        ((-∫ z, Real.log |z.1 - z.2| ∂μ.toMeasure.prod μ.toMeasure : ℝ) : EReal) := by
  have hatom : NullSingletonClass μ.toMeasure :=
    ⟨fun x ↦ by_contra fun hx ↦ h (μ.logarithmicEnergy_eq_top_of_atom hx)⟩
  have hint : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure) :=
    by_contra fun hint ↦ h (logarithmicEnergy_eq_top_of_not_integrable hμ hint)
  exact ⟨hatom, hint, μ.logarithmicEnergy_eq_neg_integral_log_abs_sub hint⟩

/-- **The logarithmic energy on the unit interval is at least `log 4`.** Every probability measure
carried by `[0, 1]` has `log 4 ≤ ∫∫ log (1 / |x - y|) dμ(x) dμ(y)`. -/
theorem log_four_le_logarithmicEnergy (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1) :
    (Real.log 4 : EReal) ≤ μ.logarithmicEnergy := by
  rcases eq_or_ne μ.logarithmicEnergy ⊤ with h | h
  · rw [h]
    exact le_top
  obtain ⟨_, hint, heq⟩ := logarithmicEnergy_eq_neg_integral_of_ne_top hμ h
  rw [heq, EReal.coe_le_coe_iff]
  linarith [integral_log_abs_sub_prod_le_neg_log_four hμ hint]

/-- **The arcsine law is the unique minimizer of the logarithmic energy on `[0, 1]`.** Among
probability measures carried by `[0, 1]`, the arcsine law is the only one with logarithmic energy
`log 4`. -/
theorem logarithmicEnergy_eq_log_four_iff (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1) :
    μ.logarithmicEnergy = Real.log 4 ↔ μ.toMeasure = arcsineMeasure := by
  constructor
  · intro h
    obtain ⟨_, -, heq⟩ :=
      logarithmicEnergy_eq_neg_integral_of_ne_top hμ (h ▸ EReal.coe_ne_top _)
    rw [heq, EReal.coe_eq_coe_iff, neg_eq_iff_eq_neg] at h
    exact (integral_log_abs_sub_prod_eq_neg_log_four_iff hμ).mp h
  · intro h
    have : NullSingletonClass μ.toMeasure := h ▸ inferInstance
    rw [μ.logarithmicEnergy_eq_neg_integral_log_abs_sub
      (h ▸ integrable_log_abs_sub_prod_arcsineMeasure ae_mem_Icc_arcsineMeasure), h,
      integral_log_abs_sub_prod_arcsineMeasure, neg_neg]

end MeasureTheory.ProbabilityMeasure

namespace TauCeti

open TauCeti.Probability

/-- `exp (-log 4) = 1 / 4` in `ℝ≥0∞`. -/
private theorem exp_neg_log_four : EReal.exp (-(Real.log 4 : EReal)) = 4⁻¹ := by
  rw [← EReal.coe_neg, EReal.exp_coe, Real.exp_neg, Real.exp_log (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- **The unit interval has logarithmic capacity `1 / 4`.** -/
theorem logarithmicCapacity_Icc_zero_one : logarithmicCapacity (Icc (0 : ℝ) 1) = 4⁻¹ := by
  refine le_antisymm (logarithmicCapacity_le_iff.mpr fun μ K hKE _ hμ ↦ ?_) ?_
  · have hμ' : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1 :=
      (measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ hx ↦ hKE (not_not.mp hx)
    rw [← exp_neg_log_four]
    exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (μ.log_four_le_logarithmicEnergy hμ'))
  · obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure ℝ, μ.toMeasure = arcsineMeasure :=
      ⟨⟨arcsineMeasure, inferInstance⟩, rfl⟩
    have hμI : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1 := hμ ▸ ae_mem_Icc_arcsineMeasure
    have hcompl : μ.toMeasure (Icc (0 : ℝ) 1)ᶜ = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hμI.mono fun _ ↦ notMem_compl_iff.mpr)
    refine le_of_eq_of_le ?_
      (exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl isCompact_Icc hcompl)
    rw [(μ.logarithmicEnergy_eq_log_four_iff hμI).mpr hμ, exp_neg_log_four]

/-- **The arcsine law is the equilibrium measure of `[0, 1]`.** Among probability measures carried
by `[0, 1]`, the arcsine law is the only one attaining the capacity: `exp (-I(μ)) = cap [0, 1]`
exactly when `μ` is the arcsine law. -/
theorem exp_neg_logarithmicEnergy_eq_logarithmicCapacity_Icc_zero_one_iff
    (μ : ProbabilityMeasure ℝ) (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ Icc (0 : ℝ) 1) :
    EReal.exp (-μ.logarithmicEnergy) = logarithmicCapacity (Icc (0 : ℝ) 1) ↔
      μ.toMeasure = arcsineMeasure := by
  rw [← μ.logarithmicEnergy_eq_log_four_iff hμ, logarithmicCapacity_Icc_zero_one,
    ← exp_neg_log_four, EReal.exp_strictMono.injective.eq_iff, neg_inj]

/-- **The interval `[a, b]` has logarithmic capacity `(b - a) / 4`.** For `b ≤ a` both sides
vanish. -/
theorem logarithmicCapacity_Icc (a b : ℝ) :
    logarithmicCapacity (Icc a b) = ENNReal.ofReal ((b - a) / 4) := by
  rw [logarithmicCapacity_Icc_eq_mul, logarithmicCapacity_Icc_zero_one,
    ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv, ENNReal.ofReal_ofNat]

/-- **The interval `[-2, 2]` has logarithmic capacity `1`.** It is the support of the standard
semicircle law. -/
theorem logarithmicCapacity_Icc_neg_two_two : logarithmicCapacity (Icc (-2 : ℝ) 2) = 1 := by
  rw [logarithmicCapacity_Icc]
  norm_num

end TauCeti
