/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Bernoulli.LikelihoodRatio
public import TauCeti.Probability.Martingale.DensityProcess.InfinitePi
import TauCeti.InformationTheory.Hellinger.Kakutani
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Martingale.DensityProcess
import TauCeti.Probability.StrongLaw
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Examples: density processes of coin tosses

Consider two coins, which give `true` with probabilities `p` and `q`. After `n` tosses `x`, their
likelihood ratio is `∏ i < n, bernoulliLikelihoodRatio p q (x i)`, with factors `p / q` and
`(1 - p) / (1 - q)`. For `0 < q < 1` it is the density of the first `n` tosses of the first coin
with respect to those of the second one.

* If `p ≠ q`, the laws of the two infinite sequences of tosses are mutually singular, and the
  product tends to `0` almost surely for the second coin and to `∞` almost surely for the first one.
* If `0 < p < 1` and `0 < q < 1`, then for tosses of a coin of parameter `r` the logarithm of the
  product divided by `n` tends almost surely to
  `r log (p / q) + (1 - r) log ((1 - p) / (1 - q))`. For `p = 3 / 4` and `q = 1 / 2` this is
  `log (3 / 4) / 2 ≈ -0.1438` for the fair coin, `r = 1 / 2`, and
  `(3 / 4) log (3 / 2) + (1 / 4) log (1 / 2) ≈ 0.1308` for the biased coin, `r = 3 / 4`.
* The criteria of `TauCeti.Probability.Martingale.DensityProcess` need a filtration that generates
  the σ-algebra. Along the trivial filtration the constant `1` is a density process of any
  probability measure with respect to any other, mutually singular or not.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Lemma 12.2.
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory
open TauCeti TauCeti.MeasureTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

namespace TauCeti.Examples.DensityProcess

variable {p q : I}

/-! ### The two infinite sequences of tosses are mutually singular -/

/-- The laws of infinitely many tosses of two coins are mutually singular exactly when the coins
have different parameters. -/
theorem infinitePi_bernoulliMeasure_mutuallySingular_iff :
    infinitePi (fun _ : ℕ ↦ Ber(true, false, p)) ⟂ₘ
      infinitePi (fun _ : ℕ ↦ Ber(true, false, q)) ↔ p ≠ q := by
  rw [infinitePi_const_mutuallySingular_iff, not_iff_not]
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ rfl⟩
  simpa [measureReal_bernoulliMeasure_singleton] using congrArg (fun m ↦ m.real {true}) h

/-- If the coins have different parameters, the likelihood ratio of the first `n` tosses, of the
coin of parameter `p` to that of parameter `q`, tends to `0` almost surely for the latter. -/
theorem ae_tendsto_prod_bernoulliLikelihoodRatio_zero (hpq : p ≠ q) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, q)),
      Tendsto (fun n ↦ ∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)) atTop (𝓝 0) := by
  by_cases hac : (q = 0 → p = 0) ∧ (q = 1 → p = 1)
  · exact (infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_zero
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      fun _ ↦ (withDensity_bernoulliLikelihoodRatio hac.1 hac.2).symm).1
        (infinitePi_bernoulliMeasure_mutuallySingular_iff.2 hpq)
  -- Otherwise the coin of parameter `q` always gives the same result, and the factors are all
  -- equal to some `c < 1`.
  rcases not_and_or.1 hac with h | h
  · obtain ⟨rfl, hp⟩ := Classical.not_imp.1 h
    have hc : bernoulliLikelihoodRatio p 0 false < 1 := by
      simpa using unitInterval.pos_iff_ne_zero.2 hp
    simpa [infinitePi_dirac, ae_dirac_eq] using ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
  · obtain ⟨rfl, hp⟩ := Classical.not_imp.1 h
    have hc : bernoulliLikelihoodRatio p 1 true < 1 := by
      simpa using unitInterval.lt_one_iff_ne_one.2 hp
    simpa [infinitePi_dirac, ae_dirac_eq] using ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc

/-- If the coins have different parameters, the likelihood ratio of the first `n` tosses, of the
coin of parameter `p` to that of parameter `q`, tends to `∞` almost surely for the former. -/
theorem ae_tendsto_prod_bernoulliLikelihoodRatio_top (hpq : p ≠ q) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, p)),
      Tendsto (fun n ↦ ∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)) atTop (𝓝 ∞) := by
  -- The likelihood ratio is the inverse of the one with the two coins exchanged.
  have hinv (t : Bool) : (bernoulliLikelihoodRatio q p t)⁻¹ = bernoulliLikelihoodRatio p q t := by
    have h0 : ENNReal.ofReal p ≠ 0 ∨ ENNReal.ofReal q ≠ 0 := by
      simp only [ne_eq, unitInterval.ofReal_eq_zero_iff]
      exact not_and_or.1 fun h ↦ hpq (h.1.trans h.2.symm)
    have h1 : ENNReal.ofReal (1 - p) ≠ 0 ∨ ENNReal.ofReal (1 - q) ≠ 0 := by
      simp only [ne_eq, unitInterval.ofReal_one_sub_eq_zero_iff]
      exact not_and_or.1 fun h ↦ hpq (h.1.trans h.2.symm)
    cases t
    · simpa using ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) h1
    · simpa using ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) h0
  have hne (n : ℕ) : ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, p)),
      bernoulliLikelihoodRatio p q (x n) ≠ 0 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber(true, false, p)) n)
      |>.quasiMeasurePreserving.ae (ae_bernoulliLikelihoodRatio_ne_zero p q)
  filter_upwards [ae_tendsto_prod_bernoulliLikelihoodRatio_zero hpq.symm, ae_all_iff.2 hne]
    with x hx hx0
  have hx' := (continuous_inv.tendsto _).comp hx
  rw [ENNReal.inv_zero] at hx'
  refine hx'.congr fun n ↦ ?_
  rw [Function.comp_apply, ENNReal.prod_inv_distrib]
  · exact Finset.prod_congr rfl fun i _ ↦ hinv (x i)
  · exact fun i _ j _ _ ↦ .inr fun h ↦ hx0 j (by rw [← hinv, h, ENNReal.inv_top])

-- The `limsup` of the likelihood ratios then has integral `0` for the coin of parameter `q`.
example (hpq : p ≠ q) :
    ∫⁻ x, limsup (fun n ↦ ∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)) atTop
      ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, q)) = 0 := by
  rw [lintegral_congr_ae ((ae_tendsto_prod_bernoulliLikelihoodRatio_zero hpq).mono
    fun _ h ↦ h.limsup_eq), lintegral_zero]

-- For two coins of the same parameter `0 < p < 1`, every density is `1`.
example (h0 : p ≠ 0) (h1 : p ≠ 1) (x : ℕ → Bool) (n : ℕ) :
    ∏ i ∈ range n, bernoulliLikelihoodRatio p p (x i) = 1 := by
  have h0' : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 h0
  have h1' : (p : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
  have h (t : Bool) : bernoulliLikelihoodRatio p p t = 1 := by
    cases t <;> simp [ENNReal.div_self, h0', h1']
  simp [h]

/-! ### The exponential rate -/

/-- If `0 < p < 1` and `0 < q < 1`, then for tosses of a coin of parameter `r` the logarithm of the
density of the first `n` tosses, divided by `n`, tends almost surely to
`r log (p / q) + (1 - r) log ((1 - p) / (1 - q))`. -/
theorem ae_tendsto_log_prod_bernoulliLikelihoodRatio_div (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (r : I) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, r)),
      Tendsto (fun n : ℕ ↦
          Real.log (∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)).toReal / n) atTop
        (𝓝 (r * Real.log (p / q) + (1 - r) * Real.log ((1 - p) / (1 - q)))) := by
  have hp0' : 0 < (p : ℝ) := unitInterval.pos_iff_ne_zero.2 hp0
  have hp1' : 0 < 1 - (p : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hp1)
  have hq0' : 0 < (q : ℝ) := unitInterval.pos_iff_ne_zero.2 hq0
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hq1)
  have ht : (bernoulliLikelihoodRatio p q true).toReal = p / q := by
    simp [ENNReal.toReal_div, hp0'.le, hq0'.le]
  have hf : (bernoulliLikelihoodRatio p q false).toReal = (1 - p) / (1 - q) := by
    simp [ENNReal.toReal_div, hp1'.le, hq1'.le]
  have hne (t : Bool) : (bernoulliLikelihoodRatio p q t).toReal ≠ 0 := by
    cases t
    · exact hf ▸ (div_pos hp1' hq1').ne'
    · exact ht ▸ (div_pos hp0' hq0').ne'
  have hlln := strong_law_ae_infinitePi Ber(true, false, r)
    (f := fun t ↦ Real.log (bernoulliLikelihoodRatio p q t).toReal) .of_finite
  rw [integral_bernoulliMeasure, ht, hf, smul_eq_mul, smul_eq_mul] at hlln
  filter_upwards [hlln] with x hx
  refine hx.congr fun n ↦ ?_
  rw [ENNReal.toReal_prod, Real.log_prod fun i _ ↦ hne (x i), smul_eq_mul, inv_mul_eq_div]

/-- The coin that gives `true` with probability `3 / 4`. -/
noncomputable abbrev threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

-- For `p = 3 / 4` and `q = 1 / 2` each toss multiplies the density by `3 / 2` or by `1 / 2`. The
-- logarithm of the density decreases at the rate `log (3 / 4) / 2 < 0` for tosses of the fair coin.
example : Real.log (3 / 4) / 2 < 0 ∧
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, unitInterval.half)),
      Tendsto (fun n : ℕ ↦ Real.log (∏ i ∈ range n,
          bernoulliLikelihoodRatio threeQuarters unitInterval.half (x i)).toReal / n)
        atTop (𝓝 (Real.log (3 / 4) / 2)) := by
  refine ⟨by linarith [Real.log_neg (x := 3 / 4) (by norm_num) (by norm_num)], ?_⟩
  have h := ae_tendsto_log_prod_bernoulliLikelihoodRatio_div (p := threeQuarters)
    (q := unitInterval.half) (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff])
    (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff]) unitInterval.half
  have he : Real.log (3 / 4) = Real.log (3 / 2) + Real.log (1 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  convert h using 4
  rw [he, unitInterval.coe_half]
  norm_num
  ring

-- For tosses of the coin of parameter `3 / 4` the logarithm of the same density increases at the
-- rate `(3 / 4) log (3 / 2) + (1 / 4) log (1 / 2) > 0`.
example : 0 < 3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) ∧
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, threeQuarters)),
      Tendsto (fun n : ℕ ↦ Real.log (∏ i ∈ range n,
          bernoulliLikelihoodRatio threeQuarters unitInterval.half (x i)).toReal / n)
        atTop (𝓝 (3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2))) := by
  constructor
  · -- The sum is `log ((3 / 2) ^ 3 * (1 / 2)) / 4 = log (27 / 16) / 4`.
    have h : Real.log (27 / 16) = 3 * Real.log (3 / 2) + Real.log (1 / 2) := by
      rw [← Nat.cast_ofNat (n := 3), ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith [Real.log_pos (x := 27 / 16) (by norm_num)]
  · have h := ae_tendsto_log_prod_bernoulliLikelihoodRatio_div (p := threeQuarters)
      (q := unitInterval.half) (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff])
      (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff]) threeQuarters
    convert h using 4
    rw [unitInterval.coe_half]
    norm_num

/-! ### The filtration has to generate the σ-algebra -/

/-- Along the trivial filtration the constant `1` is a density process of any probability measure
`μ` with respect to any probability measure `ν`, and its integral is `μ univ`. If `μ` and `ν` are
mutually singular, then `μ` is not absolutely continuous with respect to `ν`, so the criterion
`TauCeti.MeasureTheory.absolutelyContinuous_iff_lintegral_limsup_eq` fails for this filtration. -/
theorem setLIntegral_one_bot_and_not_absolutelyContinuous {Ω : Type*}
    [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ⟂ₘ ν) :
    (∀ n s, MeasurableSet[(⊥ : Filtration ℕ ‹MeasurableSpace Ω›) n] s →
        μ s = ∫⁻ _ in s, 1 ∂ν) ∧
      ∫⁻ _, limsup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop ∂ν = μ Set.univ ∧ ¬ μ ≪ ν := by
  refine ⟨fun _ s hs ↦ ?_, by simp, fun hac ↦ ?_⟩
  · rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl <;> simp
  · exact IsProbabilityMeasure.ne_zero μ (eq_zero_of_absolutelyContinuous_of_mutuallySingular hac h)

-- This applies to the laws of infinitely many tosses of two coins of different parameters.
example {p q : I} (hpq : p ≠ q) :
    ∫⁻ _, limsup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, q)) =
        infinitePi (fun _ : ℕ ↦ Ber(true, false, p)) Set.univ ∧
      ¬ infinitePi (fun _ : ℕ ↦ Ber(true, false, p)) ≪
        infinitePi (fun _ : ℕ ↦ Ber(true, false, q)) :=
  (setLIntegral_one_bot_and_not_absolutelyContinuous
    (infinitePi_bernoulliMeasure_mutuallySingular_iff.2 hpq)).right

-- Along the constant filtration of the whole σ-algebra, the density process of `μ ≪ ν` is constant,
-- equal to the density `μ.rnDeriv ν`.
example {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) : (∀ᵐ ω ∂μ, μ.rnDeriv ν ω < ∞) ∧ ∫⁻ ω, μ.rnDeriv ν ω ∂ν = μ Set.univ := by
  have hX (_ : ℕ) (s : Set Ω) (_ : MeasurableSet s) : μ s = ∫⁻ ω in s, μ.rnDeriv ν ω ∂ν :=
    (setLIntegral_rnDeriv h s).symm
  have hℱ : ⨆ n, Filtration.const ℕ ‹MeasurableSpace Ω› le_rfl n = ‹MeasurableSpace Ω› :=
    iSup_const
  constructor
  · simpa using (absolutelyContinuous_iff_ae_limsup_lt_top hℱ
      (fun _ ↦ measurable_rnDeriv μ ν) hX).1 h
  · simpa using (absolutelyContinuous_iff_lintegral_limsup_eq hℱ
      (fun _ ↦ measurable_rnDeriv μ ν) hX).1 h

end TauCeti.Examples.DensityProcess
