/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Distributions.Bernoulli.InfinitePi
import TauCeti.Probability.Martingale.DensityProcess

/-!
# Examples: density processes of coin tosses

Consider two coins, which give `true` with probabilities `p` and `q`. After `n` tosses `x`, their
likelihood ratio is `∏ i < n, bernoulliLikelihoodRatio p q (x i)`, with factors `p / q` and
`(1 - p) / (1 - q)`. For `0 < q < 1` it is the density of the first `n` tosses of the first coin
with respect to those of the second one.

* If `p ≠ q`, the product tends to `0` almost surely for the second coin
  (`TauCeti.ae_tendsto_prod_bernoulliLikelihoodRatio_zero`), so its `limsup` has integral `0`. If
  `p = q` is in `(0, 1)`, every density is `1`.
* For `p = 3 / 4` and `q = 1 / 2` the logarithm of the product divided by `n` tends almost surely to
  `log (3 / 4) / 2 ≈ -0.1438` for tosses of the fair coin, and to
  `(3 / 4) log (3 / 2) + (1 / 4) log (1 / 2) ≈ 0.1308` for tosses of the biased coin
  (`TauCeti.ae_tendsto_log_prod_bernoulliLikelihoodRatio_div`).
* The criteria of `TauCeti.Probability.Martingale.DensityProcess` need a filtration that generates
  the σ-algebra. Along the trivial filtration the constant `1` is a density process of any
  probability measure with respect to any other, mutually singular or not.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Lemma 12.2.
-/

public section

open Filter Finset MeasureTheory Measure ProbabilityTheory
open TauCeti TauCeti.MeasureTheory
open scoped ENNReal Topology unitInterval

namespace TauCeti.Examples.DensityProcess

variable {p q : I}

/-! ### The likelihood ratio of the first tosses -/

-- If the coins have different parameters, the `limsup` of the likelihood ratios has integral `0`
-- for the coin of parameter `q`.
example (hpq : p ≠ q) :
    ∫⁻ x, limsup (fun n ↦ ∏ i ∈ range n, bernoulliLikelihoodRatio p q (x i)) atTop
      ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, q)) = 0 := by
  rw [lintegral_congr_ae ((ae_tendsto_prod_bernoulliLikelihoodRatio_zero hpq).mono
    fun _ h ↦ h.limsup_eq), lintegral_zero]

-- For two coins of the same parameter `0 < p < 1`, every density is `1`.
example (h0 : p ≠ 0) (h1 : p ≠ 1) (x : ℕ → Bool) (n : ℕ) :
    ∏ i ∈ range n, bernoulliLikelihoodRatio p p (x i) = 1 := by
  simp [h0, h1]

/-! ### The exponential rate -/

/-- The coin that gives `true` with probability `3 / 4`. -/
private noncomputable abbrev threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

/-- For `p = 3 / 4` and `q = 1 / 2` each toss multiplies the likelihood ratio by `3 / 2` or by
`1 / 2`. So for tosses of a coin of parameter `r` its logarithm divided by `n` tends almost surely
to `r log (3 / 2) + (1 - r) log (1 / 2)`. -/
private theorem ae_tendsto_log_prod_threeQuarters_half (r : I) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, r)),
      Tendsto (fun n : ℕ ↦ Real.log (∏ i ∈ range n,
          bernoulliLikelihoodRatio threeQuarters unitInterval.half (x i)).toReal / n)
        atTop (𝓝 (r * Real.log (3 / 2) + (1 - r) * Real.log (1 / 2))) := by
  have ht : (threeQuarters : ℝ) / unitInterval.half = 3 / 2 := by norm_num [unitInterval.coe_half]
  have hf : (1 - threeQuarters : ℝ) / (1 - unitInterval.half) = 1 / 2 := by
    norm_num [unitInterval.coe_half]
  have h := ae_tendsto_log_prod_bernoulliLikelihoodRatio_div (p := threeQuarters)
    (q := unitInterval.half) (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff])
    (by norm_num [Subtype.ext_iff]) (by norm_num [Subtype.ext_iff]) r
  rwa [ht, hf] at h

-- The logarithm of the density for `p = 3 / 4` and `q = 1 / 2` decreases at the rate
-- `log (3 / 4) / 2 < 0` for tosses of the fair coin.
example : Real.log (3 / 4) / 2 < 0 ∧
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, unitInterval.half)),
      Tendsto (fun n : ℕ ↦ Real.log (∏ i ∈ range n,
          bernoulliLikelihoodRatio threeQuarters unitInterval.half (x i)).toReal / n)
        atTop (𝓝 (Real.log (3 / 4) / 2)) := by
  refine ⟨by linarith [Real.log_neg (x := 3 / 4) (by norm_num) (by norm_num)], ?_⟩
  have hlog : Real.log (3 / 4) = Real.log (3 / 2) + Real.log (1 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hrate : Real.log (3 / 4) / 2 =
      unitInterval.half * Real.log (3 / 2) + (1 - unitInterval.half) * Real.log (1 / 2) := by
    rw [hlog, unitInterval.coe_half]
    ring
  rw [hrate]
  exact ae_tendsto_log_prod_threeQuarters_half _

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
  · have hrate : 3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) =
        threeQuarters * Real.log (3 / 2) + (1 - threeQuarters) * Real.log (1 / 2) := by
      norm_num
    rw [hrate]
    exact ae_tendsto_log_prod_threeQuarters_half _

end TauCeti.Examples.DensityProcess

namespace MeasureTheory.Measure.MutuallySingular

/-! ### The filtration has to generate the σ-algebra -/

/-- Let `μ` and `ν` be mutually singular probability measures. Along the trivial filtration the
constant `1` is a density process of `μ` with respect to `ν`, and its integral is `μ univ`, but `μ`
is not absolutely continuous with respect to `ν`. So the criterion
`TauCeti.MeasureTheory.absolutelyContinuous_iff_lintegral_limsup_eq` fails for this filtration.
Only the last claim uses the mutual singularity. -/
theorem setLIntegral_one_bot_and_not_absolutelyContinuous {Ω : Type*}
    [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ ⟂ₘ ν) :
    (∀ n s, MeasurableSet[(⊥ : Filtration ℕ ‹MeasurableSpace Ω›) n] s →
        μ s = ∫⁻ _ in s, 1 ∂ν) ∧
      ∫⁻ _, limsup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop ∂ν = μ Set.univ ∧ ¬ μ ≪ ν := by
  refine ⟨fun n s hs ↦ ?_, by simp, fun hac ↦ ?_⟩
  · have hbot (n : ℕ) : (⊥ : Filtration ℕ ‹MeasurableSpace Ω›) n = ⊥ := Filtration.const_apply n
    rw [hbot] at hs
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl <;> simp
  · exact IsProbabilityMeasure.ne_zero μ (eq_zero_of_absolutelyContinuous_of_mutuallySingular hac h)

end MeasureTheory.Measure.MutuallySingular

namespace TauCeti.Examples.DensityProcess

-- This applies to the laws of infinitely many tosses of two coins of different parameters.
example {p q : I} (hpq : p ≠ q) :
    ∫⁻ _, limsup (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop ∂infinitePi (fun _ : ℕ ↦ Ber(true, false, q)) =
        infinitePi (fun _ : ℕ ↦ Ber(true, false, p)) Set.univ ∧
      ¬ infinitePi (fun _ : ℕ ↦ Ber(true, false, p)) ≪
        infinitePi (fun _ : ℕ ↦ Ber(true, false, q)) :=
  (infinitePi_bernoulliMeasure_mutuallySingular_iff.2
    hpq).setLIntegral_one_bot_and_not_absolutelyContinuous.right

-- Along the constant filtration of the whole σ-algebra, the density process of `μ ≪ ν` is constant,
-- equal to the density `μ.rnDeriv ν`.
example {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≪ ν) : (∀ᵐ ω ∂μ, μ.rnDeriv ν ω < ∞) ∧ ∫⁻ ω, μ.rnDeriv ν ω ∂ν = μ Set.univ := by
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.const ℕ _ le_rfl
  have hconst (n : ℕ) : ℱ n = ‹MeasurableSpace Ω› := Filtration.const_apply n
  have hℱ : ⨆ n, ℱ n = ‹MeasurableSpace Ω› := by simp only [hconst, iSup_const]
  have hm (n : ℕ) : Measurable[ℱ n] (μ.rnDeriv ν) := by
    rw [hconst]
    exact measurable_rnDeriv μ ν
  have hX (n : ℕ) (s : Set Ω) (_ : MeasurableSet[ℱ n] s) : μ s = ∫⁻ ω in s, μ.rnDeriv ν ω ∂ν :=
    (setLIntegral_rnDeriv h s).symm
  constructor
  · simpa using (absolutelyContinuous_iff_ae_limsup_lt_top hℱ hm hX).1 h
  · simpa using (absolutelyContinuous_iff_lintegral_limsup_eq hℱ hm hX).1 h

end TauCeti.Examples.DensityProcess
