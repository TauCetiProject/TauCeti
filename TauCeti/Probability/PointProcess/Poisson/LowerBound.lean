/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Poisson.Chernoff
import TauCeti.Probability.Moments.Poisson.Tail
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Lower bounds for counts and extremes of a Poisson random measure

This file bounds from below how many points a Poisson random measure puts in a set, and how large a
function is at its points.

The first result says that a set of intensity at least `8` holds at least half of its mean number
of points with probability at least `1 / 2`.

The second result is a criterion for an infinite mean. Let `f` be a nonnegative function whose
integral over `{t ≤ f}` against the intensity `Λ` is infinite for every `t`. The largest value of
`f` at the points of the random measure then has infinite mean. Indeed it is at least `t` with
probability `1 - exp (-Λ {t ≤ f})`, which is comparable to `Λ {t ≤ f}` when the latter is at most
`1` and is bounded below otherwise. The criterion is stated for any random variable whose upper tail
dominates a multiple of these probabilities for large `t`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.half_le_measure_half_le_apply`: a set of
  intensity at least `8` holds at least half of its mean number of points with probability at least
  `1 / 2`.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_eq_top_of_eventually_mul_measure_le`: the
  criterion for an infinite mean.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- **A Poisson count is rarely below half of its mean.** A Poisson random measure gives a set `A`
of intensity at least `8` at least half of its mean mass with probability at least `1 / 2`. The
intensity of `A` may be infinite. -/
theorem IsPoissonRandomMeasure.half_le_measure_half_le_apply
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (h8 : 8 ≤ Λ A) :
    1 / 2 ≤ P {ω | Λ A / 2 ≤ N ω A} := by
  have := h.isProbabilityMeasure
  rcases eq_or_ne (Λ A) ∞ with htop | hfin
  · have h1 : P {ω | Λ A / 2 ≤ N ω A} = 1 :=
      (measure_congr (eventuallyEqSet_univ.2
        ((h.ae_eq_top hA htop).mono fun ω hω ↦ by simp [hω]))).trans measure_univ
    rw [h1]
    exact ENNReal.half_le_self
  have h8' : (8 : ℝ) ≤ (Λ A).toNNReal := by
    simpa [ENNReal.coe_toNNReal_eq_toReal] using ENNReal.toReal_mono hfin h8
  have hcount : Measurable fun ω ↦ N ω A := (measurable_coe hA).comp h.measurable
  have hmeas : MeasurableSet {ω | Λ A / 2 ≤ N ω A} := measurableSet_le measurable_const hcount
  -- By the Chernoff bound the complement has probability at most `exp (-1) ≤ 1 / 2`.
  have hcompl : P {ω | Λ A / 2 ≤ N ω A}ᶜ ≤ 1 / 2 := by
    have hlow := (h.hasLaw_toReal hA hfin.lt_top).hasPoissonLowerMGF_map_cast_poissonMeasure
      |>.measureReal_le_le_exp_neg_sq_mul_div_two (δ := 1 / 2) (by norm_num)
    calc P {ω | Λ A / 2 ≤ N ω A}ᶜ
        ≤ P {ω | (N ω A).toReal ≤ (1 - 1 / 2) * (Λ A).toNNReal} := by
          refine measure_mono fun ω hω ↦ ?_
          have := ENNReal.toReal_mono (ENNReal.div_ne_top hfin two_ne_zero) (not_le.1 hω).le
          rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at this
          rw [mem_ofPred_eq, ENNReal.coe_toNNReal_eq_toReal]
          linarith
      _ = ENNReal.ofReal (P.real {ω | (N ω A).toReal ≤ (1 - 1 / 2) * (Λ A).toNNReal}) := by simp
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal (hlow.trans ?_)
          have := Real.exp_neg_one_lt_half
          exact (Real.exp_le_exp.2 (by linarith)).trans this.le
      _ = 1 / 2 := by simp
  rw [prob_compl_eq_one_sub hmeas] at hcompl
  rw [← ENNReal.sub_half ENNReal.one_ne_top]
  exact tsub_le_iff_tsub_le.1 hcompl

/-- If the integral of `f` over `{t ≤ f}` is infinite for every `t`, then so is the integral over
large `t` of the probability that a Poisson random measure charges `{t ≤ f}`. -/
private theorem setLIntegral_Ioi_one_sub_expNeg_eq_top {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfΛ : ∀ t : ℝ≥0, ∫⁻ x in {x | t ≤ f x}, f x ∂Λ = ∞) (a : ℝ) :
    ∃ b ≥ a, ∫⁻ t in Ioi b, (1 - (ENNReal.expNeg (Λ {x | ENNReal.ofReal t ≤ f x}) : ℝ≥0∞)) = ∞ := by
  have hanti : Antitone fun t : ℝ ↦ Λ {x | ENNReal.ofReal t ≤ f x} := fun s t hst ↦
    measure_mono fun x hx ↦ (ENNReal.ofReal_le_ofReal hst).trans hx
  by_cases hsmall : ∃ t : ℝ, Λ {x | ENNReal.ofReal t ≤ f x} ≤ 1
  · obtain ⟨t, ht⟩ := hsmall
    set b := max t (max a 0)
    have hb0 : 0 ≤ b := (le_max_right a 0).trans (le_max_right _ _)
    set S : Set X := {x | ENNReal.ofReal b ≤ f x}
    have hS : Λ S ≤ 1 := (hanti (le_max_left _ _)).trans ht
    -- The layer-cake formula on `S`: the levels up to `b` contribute at most `b`.
    have hint : ∫⁻ t in Ioi b, Λ {x | ENNReal.ofReal t ≤ f x} = ∞ := by
      have h1 := hfΛ b.toNNReal
      rw [lintegral_eq_lintegral_measure_ofReal_le _ hf.aemeasurable, ← Ioc_union_Ioi_eq_Ioi hb0,
        lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), ENNReal.add_eq_top] at h1
      refine h1.elim (fun h2 ↦ absurd h2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (b := ENNReal.ofReal b) ?_)) fun h2 ↦ ?_
      · have h3 (t : ℝ) : (Λ.restrict {x | (b.toNNReal : ℝ≥0∞) ≤ f x})
            {x | ENNReal.ofReal t ≤ f x} ≤ 1 :=
          (measure_mono (subset_univ _)).trans ((restrict_apply_univ _).trans_le hS)
        exact (setLIntegral_mono measurable_const fun t _ ↦ h3 t).trans (by simp)
      · exact top_unique (h2.ge.trans (lintegral_mono fun t ↦ restrict_apply_le _ _))
    refine ⟨b, (le_max_left a 0).trans (le_max_right _ _), top_unique ?_⟩
    calc ∞ = (ENNReal.expNeg 1 : ℝ≥0∞) * ∫⁻ t in Ioi b, Λ {x | ENNReal.ofReal t ≤ f x} := by
          rw [hint, ENNReal.mul_top]
          simp
      _ ≤ ∫⁻ t in Ioi b, (ENNReal.expNeg 1 : ℝ≥0∞) * Λ {x | ENNReal.ofReal t ≤ f x} :=
          lintegral_const_mul_le _ _
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          refine le_trans ?_ (ENNReal.mul_expNeg_le_one_sub_expNeg _)
          rw [mul_comm]
          gcongr
          exact ENNReal.antitone_expNeg ((hanti (le_of_lt ht)).trans hS)
  · push Not at hsmall
    refine ⟨a, le_rfl, top_unique ?_⟩
    calc ∞ = ∫⁻ _ in Ioi a, (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
          exact (tsub_pos_of_lt (ENNReal.expNeg_lt_one one_ne_zero)).ne'
      _ ≤ _ := lintegral_mono fun t ↦ ENNReal.monotone_one_sub_expNeg (hsmall t).le

/-- **A criterion for an infinite mean.** Let `f` be a nonnegative function on the state space of a
Poisson random measure whose integral over `{t ≤ f}` against the intensity is infinite for every
`t`. If the upper tail of a random variable `Y` is, for large `t`, at least a fixed multiple of the
probability that `f ≥ t` at some point of the random measure, then `Y` has infinite mean. -/
theorem IsPoissonRandomMeasure.lintegral_eq_top_of_eventually_mul_measure_le
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfΛ : ∀ t : ℝ≥0, ∫⁻ x in {x | t ≤ f x}, f x ∂Λ = ∞) {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P)
    {c : ℝ≥0∞} (hc : c ≠ 0)
    (hle : ∀ᶠ t : ℝ in atTop, c * P {ω | N ω {x | ENNReal.ofReal t ≤ f x} ≠ 0} ≤
      P {ω | ENNReal.ofReal t ≤ Y ω}) :
    ∫⁻ ω, Y ω ∂P = ∞ := by
  have := h.isProbabilityMeasure
  obtain ⟨a, ha⟩ := eventually_atTop.1 hle
  obtain ⟨b, hab, hb⟩ := setLIntegral_Ioi_one_sub_expNeg_eq_top hf hfΛ (max a 0)
  rw [lintegral_eq_lintegral_measure_ofReal_le P hY]
  refine top_unique ?_
  calc ∞ = c * ∫⁻ t in Ioi b, (1 - (ENNReal.expNeg (Λ {x | ENNReal.ofReal t ≤ f x}) : ℝ≥0∞)) := by
        rw [hb, ENNReal.mul_top hc]
    _ ≤ ∫⁻ t in Ioi b, c * (1 - (ENNReal.expNeg (Λ {x | ENNReal.ofReal t ≤ f x}) : ℝ≥0∞)) :=
        lintegral_const_mul_le _ _
    _ ≤ ∫⁻ t in Ioi b, P {ω | ENNReal.ofReal t ≤ Y ω} := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have hA : MeasurableSet {x | ENNReal.ofReal t ≤ f x} := measurableSet_le measurable_const hf
        have h0 : MeasurableSet {ω | N ω {x | ENNReal.ofReal t ≤ f x} = 0} :=
          (measurable_coe hA).comp h.measurable (measurableSet_singleton 0)
        rw [← h.measure_apply_eq_zero_eq_expNeg hA, ← prob_compl_eq_one_sub h0]
        exact ha t ((le_max_left a 0).trans (hab.trans (le_of_lt ht)))
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi ((le_max_right a 0).trans hab))

end TauCeti.Probability
