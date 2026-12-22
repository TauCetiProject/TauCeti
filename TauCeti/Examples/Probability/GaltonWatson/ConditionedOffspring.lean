/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.OffspringSum.Conditioning
public import TauCeti.Probability.Distributions.Geometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.PSeries
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.Distributions.Sums
import TauCeti.Probability.GaltonWatson.OffspringSum.LowerBound
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Examples: offspring numbers conditioned on their sum

Worked values for `n` independent offspring numbers conditioned on adding up to `n - 1`, which
illustrate `MeasureTheory.Measure.tendsto_cond_offspring_prefix` and its hypotheses.

* Geometric offspring of parameter `½`, a critical law: the conditioned word is uniform among the
  words of length `n` and sum `n - 1`, and its first letter is `0` with probability exactly `½` for
  every `n ≥ 2`, which is also the probability before conditioning.
* The law `½ δ₀ + ½ δ₁`, of mean `½`: the first conditioned number is `0` with probability `1 / n`,
  which tends to `0` and not to `½`. The conditioning event has probability `n / 2 ^ n`. So the mean
  of the offspring law has to be `1`.
* A critical law with `ν {k}` proportional to `k ^ (-5/2)` for `k ≥ 2`: its second moment is
  infinite, and the theorems apply to it.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Section 10.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Finset
open unitInterval (half)
open scoped ENNReal Topology

namespace TauCeti.Examples.ConditionedOffspring

theorem half_ne_zero : half ≠ 0 := fun h ↦ by simpa using congrArg Subtype.val h

/-! ### Geometric offspring -/

theorem geometricMeasure_half_singleton (k : ℕ) :
    geometricMeasure half {k} = 2⁻¹ ^ (k + 1) := by
  rw [geometricMeasure_singleton half_ne_zero, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos
    two_pos, ← ENNReal.ofReal_pow (by norm_num)]
  congr 1
  norm_num [pow_succ]

theorem offspringMean_geometricMeasure_half : (geometricMeasure half).offspringMean = 1 := by
  rw [offspringMean_def, Probability.lintegral_cast_geometricMeasure]
  norm_num

theorem offspringSpan_geometricMeasure_half : (geometricMeasure half).offspringSpan = 1 :=
  Nat.dvd_one.1 (offspringSpan_dvd (by simp [geometricMeasure_half_singleton]))

/-- The sum of `n + 1` geometric offspring numbers of parameter `½` is `k` with probability
`(n + k).choose n / 2 ^ (n + k + 1)`. -/
theorem convolutionPower_geometricMeasure_half (n k : ℕ) :
    (geometricMeasure half).convolutionPower (n + 1) {k} =
      (n + k).choose n * 2⁻¹ ^ (n + k + 1) := by
  have hlaw := (map_sum_pi_eq_convolutionPower (ι := Fin (n + 1))
    (geometricMeasure half)).symm.trans (Probability.map_sum_pi_geometricMeasure half_ne_zero)
  rw [Fintype.card_fin] at hlaw
  have hhalf : (1 - (half : ℝ)) = half := by norm_num
  rw [← ofReal_measureReal, hlaw, Probability.negativeBinomialMeasure_real_singleton_natCast
    (by norm_num) half.property.2, hhalf, mul_assoc, ← pow_add, ENNReal.ofReal_mul
    (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by simp),
    unitInterval.coe_half, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
    Nat.add_right_comm n 1 k, Nat.add_sub_cancel, Nat.choose_symm_add]

/-- With geometric offspring of parameter `½`, the first of `n ≥ 2` offspring numbers conditioned on
adding up to `n - 1` is `0` with probability exactly `½`. Here `n = m + 2`. -/
theorem cond_apply_zero_geometricMeasure_half (m : ℕ) :
    (infinitePi fun _ : ℕ ↦ geometricMeasure half)[|{x : ℕ → ℕ |
      ∑ i ∈ range (m + 2), x i + 1 = m + 2}] {x : ℕ → ℕ | x 0 = 0} = 2⁻¹ := by
  -- `C(2m + 2, m + 1) = 2 C(2m + 1, m)`.
  have hchoose : (m + 1 + (m + 1)).choose (m + 1) = 2 * (m + (m + 1)).choose m := by
    rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_succ_eq_two_mul_choose,
      two_mul m, add_assoc]
  have hne : ((m + (m + 1)).choose m : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  have hpow : (2⁻¹ : ℝ≥0∞) ^ (m + (m + 1) + 1) ≠ 0 := by simp
  have hpow' : (2⁻¹ : ℝ≥0∞) ^ (m + (m + 1) + 1) ≠ ∞ := by simp
  rw [cond_offspring_zero_eq, convolutionPower_geometricMeasure_half,
    convolutionPower_geometricMeasure_half, geometricMeasure_half_singleton, hchoose]
  set a : ℝ≥0∞ := ((m + (m + 1)).choose m : ℝ≥0∞) * 2⁻¹ ^ (m + (m + 1) + 1) with ha
  have ha0 : a ≠ 0 := mul_ne_zero hne hpow
  have hat : a ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hpow'
  have hden : ((2 * (m + (m + 1)).choose m : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (m + 1 + (m + 1) + 1) = a := by
    rw [show m + 1 + (m + 1) + 1 = m + (m + 1) + 1 + 1 by ring, pow_succ, ha]
    push_cast
    calc _ = (2 * 2⁻¹) * (((m + (m + 1)).choose m : ℝ≥0∞) * 2⁻¹ ^ (m + (m + 1) + 1)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [hden, zero_add, pow_one, mul_left_comm, ENNReal.inv_mul_cancel ha0 hat, mul_one]

/-- With geometric offspring of parameter `½`, the word of `n` offspring numbers conditioned on
adding up to `n - 1` is uniform among the `(2 n - 2).choose (n - 1)` words of length `n` and sum
`n - 1`. Here `n = m + 1`. -/
theorem cond_apply_word_geometricMeasure_half {m : ℕ} (y : Fin (m + 1) → ℕ) (hy : ∑ i, y i = m) :
    (infinitePi fun _ : ℕ ↦ geometricMeasure half)[|{x : ℕ → ℕ |
      ∑ i ∈ range (m + 1), x i + 1 = m + 1}] {x : ℕ → ℕ | ∀ i : Fin (m + 1), x i = y i} =
        (((m + m).choose m : ℕ) : ℝ≥0∞)⁻¹ := by
  have hpow : (2⁻¹ : ℝ≥0∞) ^ (m + m + 1) ≠ 0 := by simp
  have hpow' : (2⁻¹ : ℝ≥0∞) ^ (m + m + 1) ≠ ∞ := by simp
  have hword : ∏ i, geometricMeasure half {y i} = 2⁻¹ ^ (m + m + 1) := by
    simp only [geometricMeasure_half_singleton, prod_pow_eq_pow_sum, sum_add_distrib, hy, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← add_assoc]
  rw [cond_offspring_setOf_forall_eq _ Fin.val_injective Fin.isLt, hword, hy,
    convolutionPower_geometricMeasure_half, Fintype.card_fin, Nat.sub_self, convolutionPower_zero,
    ENNReal.mul_inv (.inr hpow') (.inr hpow), mul_assoc]
  simp [ENNReal.inv_mul_cancel hpow hpow']

-- The general theorem gives the same limit, and the limits for all words.
example {ℓ : ℕ} (y : Fin ℓ → ℕ) :
    Tendsto (fun j : ℕ ↦ (infinitePi fun _ : ℕ ↦ geometricMeasure half)[|{x : ℕ → ℕ |
      ∑ i ∈ range (j + 1), x i + 1 = j + 1}] {x : ℕ → ℕ | ∀ i : Fin ℓ, x i = y i}) atTop
      (𝓝 (∏ i, 2⁻¹ ^ (y i + 1))) := by
  have h := tendsto_cond_offspring_prefix _ offspringMean_geometricMeasure_half
    (by
      rw [geometricMeasure_half_singleton]
      exact (pow_lt_one₀ zero_le ENNReal.one_half_lt_one two_ne_zero).ne) y
  simpa only [offspringSpan_geometricMeasure_half, one_mul, geometricMeasure_half_singleton] using h

/-! ### Criticality is needed -/

/-- For the offspring law `½ δ₀ + ½ δ₁`, the sum of `n` offspring numbers is `k` with probability
`n.choose k / 2 ^ n`. For `k = n - 1` this is `n / 2 ^ n`: the conditioning event is exponentially
unlikely. -/
theorem convolutionPower_bernoulliMeasure_half (n k : ℕ) :
    (bernoulliMeasure (1 : ℕ) 0 half).convolutionPower n {k} = n.choose k * 2⁻¹ ^ n := by
  rw [Probability.bernoulliMeasure_convolutionPower, binomial_singleton]
  obtain hk | hk := lt_or_ge n k
  · simp [Nat.choose_eq_zero_of_lt hk]
  have hhalf : (1 - (half : ℝ)) = half := by norm_num
  rw [hhalf, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by simp), unitInterval.coe_half, one_div,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- For the offspring law `½ δ₀ + ½ δ₁`, the first of `n` offspring numbers conditioned on adding up
to `n - 1` is `0` with probability `1 / n`. Here `n = m + 1`. -/
theorem cond_apply_zero_bernoulliMeasure_half (m : ℕ) :
    (infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 half)[|{x : ℕ → ℕ |
      ∑ i ∈ range (m + 1), x i + 1 = m + 1}] {x : ℕ → ℕ | x 0 = 0} = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h0 : bernoulliMeasure (1 : ℕ) 0 half {0} = 2⁻¹ := by
    simpa using convolutionPower_bernoulliMeasure_half 1 0
  have hpow : (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≠ 0 := by simp
  have hpow' : (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≠ ∞ := by simp
  rw [cond_offspring_zero_eq, convolutionPower_bernoulliMeasure_half,
    convolutionPower_bernoulliMeasure_half, h0, Nat.choose_succ_self_right, Nat.choose_self,
    Nat.cast_one, one_mul, ← pow_succ', ENNReal.mul_inv (.inr hpow') (.inr hpow), mul_assoc,
    ENNReal.inv_mul_cancel hpow hpow', mul_one]

-- So the conclusion of the general theorem fails: the limit is `0`, not `ν {0} = ½`.
example : Tendsto (fun m : ℕ ↦
    (infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℕ) 0 half)[|{x : ℕ → ℕ |
      ∑ i ∈ range (m + 1), x i + 1 = m + 1}] {x : ℕ → ℕ | x 0 = 0}) atTop (𝓝 0) := by
  simp only [cond_apply_zero_bernoulliMeasure_half]
  exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)

/-! ### A critical law of infinite variance -/

/-- The shifted Riemann series `∑ (k + 2) ^ s` converges exactly when `s < -1`. -/
theorem summable_natCast_add_two_rpow {s : ℝ} :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ s) ↔ s < -1 :=
  (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ s) 2).trans Real.summable_nat_rpow

/-- The mass `c (k + 2) ^ (-5/2)` of `k + 2`, where `1 / c = ∑ (k + 2) ^ (-3/2)`. -/
noncomputable def heavyWeight (k : ℕ) : ℝ :=
  ((k + 2 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) / ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)

/-- The offspring law with mass `c k ^ (-5/2)` at each `k ≥ 2`, where `c` is chosen such that the
mean is `1`, and the remaining mass at `0`. -/
noncomputable def heavyLaw : Measure ℕ :=
  ENNReal.ofReal (1 - ∑' k, heavyWeight k) • dirac 0 +
    Measure.sum fun k ↦ ENNReal.ofReal (heavyWeight k) • dirac (k + 2)

theorem heavyWeight_def (k : ℕ) :
    heavyWeight k =
      ((k + 2 : ℕ) : ℝ) ^ (-(5 / 2) : ℝ) / ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := (rfl)

theorem heavyLaw_def :
    heavyLaw = ENNReal.ofReal (1 - ∑' k, heavyWeight k) • dirac 0 +
      Measure.sum fun k ↦ ENNReal.ofReal (heavyWeight k) • dirac (k + 2) := (rfl)

theorem tsum_rpow_pos : 0 < ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) :=
  (summable_natCast_add_two_rpow.2 (by norm_num)).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

theorem heavyWeight_pos (k : ℕ) : 0 < heavyWeight k :=
  div_pos (by positivity) tsum_rpow_pos

theorem summable_heavyWeight : Summable heavyWeight :=
  (summable_natCast_add_two_rpow.2 (by norm_num)).div_const _

/-- The normalization of `heavyWeight` makes the mean equal to `1`. -/
theorem hasSum_mul_heavyWeight : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * heavyWeight k) 1 := by
  have h := (summable_natCast_add_two_rpow (s := -(3 / 2)).2 (by norm_num)).hasSum.div_const
    (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
  rw [div_self tsum_rpow_pos.ne'] at h
  refine h.congr_fun fun k ↦ ?_
  have hk : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  rw [heavyWeight, ← mul_div_assoc, ← Real.rpow_one_add' hk.le (by norm_num)]
  norm_num

/-- Integrals against `heavyLaw` are weighted sums. -/
theorem lintegral_heavyLaw (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂heavyLaw = ENNReal.ofReal (1 - ∑' k, heavyWeight k) * f 0 +
      ∑' k, ENNReal.ofReal (heavyWeight k) * f (k + 2) := by
  simp [heavyLaw, lintegral_sum_measure]

instance : IsProbabilityMeasure heavyLaw := by
  have hle : ∑' k, heavyWeight k ≤ 1 := by
    rw [← hasSum_mul_heavyWeight.tsum_eq]
    refine summable_heavyWeight.tsum_le_tsum (fun k ↦ ?_) hasSum_mul_heavyWeight.summable
    exact le_mul_of_one_le_left (heavyWeight_pos k).le (by norm_cast; omega)
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_heavyLaw]
  simp only [mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (heavyWeight_pos k).le) summable_heavyWeight,
    ← ENNReal.ofReal_add (sub_nonneg.2 hle) (tsum_nonneg fun k ↦ (heavyWeight_pos k).le),
    sub_add_cancel, ENNReal.ofReal_one]

theorem offspringMean_heavyLaw : heavyLaw.offspringMean = 1 := by
  rw [offspringMean_def, lintegral_heavyLaw, Nat.cast_zero, mul_zero, zero_add,
    ← ENNReal.ofReal_one, ← hasSum_mul_heavyWeight.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (heavyWeight_pos k).le)
      hasSum_mul_heavyWeight.summable]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]

/-- The second moment of `heavyLaw` is infinite. -/
theorem lintegral_sq_heavyLaw : ∫⁻ k, (k : ℝ≥0∞) ^ 2 ∂heavyLaw = ∞ := by
  rw [lintegral_heavyLaw, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  by_contra h
  have hsum := (ENNReal.summable_toReal h).mul_right (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ))
  refine absurd (summable_natCast_add_two_rpow (s := -(1 / 2)).1 (hsum.congr fun k ↦ ?_))
    (by norm_num)
  have hk : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (heavyWeight_pos k).le, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, heavyWeight, mul_right_comm, div_mul_cancel₀ _ tsum_rpow_pos.ne',
    ← Real.rpow_natCast _ 2, ← Real.rpow_add hk]
  norm_num

theorem heavyLaw_singleton_add_two (k : ℕ) :
    heavyLaw {k + 2} = ENNReal.ofReal (heavyWeight k) := by
  have h (j : ℕ) : dirac (j + 2) {k + 2} = if j = k then (1 : ℝ≥0∞) else 0 := by
    simp [Set.indicator_apply]
  simp [heavyLaw, Measure.sum_apply, h]

theorem heavyLaw_singleton_zero : heavyLaw {0} = ENNReal.ofReal (1 - ∑' k, heavyWeight k) := by
  rw [← lintegral_indicator_one (measurableSet_singleton _), lintegral_heavyLaw]
  simp

theorem heavyLaw_singleton_one : heavyLaw {1} = 0 := by
  rw [← lintegral_indicator_one (measurableSet_singleton _), lintegral_heavyLaw]
  simp

theorem offspringSpan_heavyLaw : heavyLaw.offspringSpan = 1 := by
  have h (k : ℕ) : heavyLaw.offspringSpan ∣ k + 2 := offspringSpan_dvd (by
    rw [heavyLaw_singleton_add_two]
    exact (ENNReal.ofReal_pos.2 (heavyWeight_pos k)).ne')
  exact Nat.dvd_one.1 ((Nat.dvd_add_right (h 0)).1 (h 1))

-- No moment beyond the mean is needed: the first conditioned numbers become independent.
example {ℓ : ℕ} (y : Fin ℓ → ℕ) :
    Tendsto (fun j : ℕ ↦ (infinitePi fun _ : ℕ ↦ heavyLaw)[|{x : ℕ → ℕ |
      ∑ i ∈ range (j + 1), x i + 1 = j + 1}] {x : ℕ → ℕ | ∀ i : Fin ℓ, x i = y i}) atTop
      (𝓝 (∏ i, heavyLaw {y i})) := by
  simpa only [offspringSpan_heavyLaw, one_mul] using
    tendsto_cond_offspring_prefix _ offspringMean_heavyLaw (by simp [heavyLaw_singleton_one]) y

-- The conditioning event is not exponentially unlikely either.
example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (Real.exp (-ε * (n + 1 : ℕ))) ≤ heavyLaw.convolutionPower (n + 1) {n} := by
  simpa only [offspringSpan_heavyLaw, one_mul] using eventually_exp_neg_le_convolutionPower _
    offspringMean_heavyLaw (by simp [heavyLaw_singleton_one]) hε

end TauCeti.Examples.ConditionedOffspring
