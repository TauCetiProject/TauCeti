/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import TauCeti.Analysis.SpecificLimits.MaxOneSubPow
import TauCeti.Dynamics.Circle.BinaryExpansion.Haar
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Digits
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SelfSimilarMeasure
import TauCeti.Topology.UnitInterval.Half

/-!
# The biased binary law

For `p` in `[0, 1]` the *biased binary law* `TauCeti.biasedBinary p` is the law of the real number
`0.d₀d₁d₂…` in base `2` whose digits are independent and equal to `0` with probability `p`.

Splitting off the first digit gives the equation `F x = p * F (2 * x) + (1 - p) * F (2 * x - 1)` for
its distribution function `F`. It follows that `F` divides its increase over a dyadic interval
`[j / 2 ^ n, (j + 1) / 2 ^ n]` between the left and the right half in the ratio `p : 1 - p`, and
that this increase is at most `max p (1 - p) ^ n`. So for `0 < p < 1` the law has no atoms.
If also `p ≠ 1 / 2`, then `F` increases by different amounts over the two halves of every dyadic
interval in `[0, 1]`.

## Main definitions and results

* `TauCeti.biasedBinary`: the biased binary law.
* `TauCeti.cdf_biasedBinary_eq`: the equation for its distribution function.
* `TauCeti.cdf_biasedBinary_midpoint_sub`: the increase over the left half of a dyadic interval is
  `p` times the increase over the interval.
* `TauCeti.cdf_biasedBinary_sub_le`: the increase over a dyadic interval of length `2⁻ⁿ` is at most
  `max p (1 - p) ^ n`.
* `TauCeti.nullSingletonClass_biasedBinary`: for `0 < p < 1` the law has no atoms.
* `TauCeti.biasedBinary_half`: for `p = 1 / 2` the law is the uniform distribution on `[0, 1]`.
* `TauCeti.map_infinitePi_bernoulliMeasure_ofDigits`: the law in terms of independent coin tosses
  with values in `Bool`. For a fair coin the number they code is uniformly distributed in `[0, 1]`
  (`TauCeti.map_infinitePi_bernoulliMeasure_half_ofDigits`).

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Example 31.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace TauCeti

variable {p : I}

/-- The law of the real number `0.d₀d₁d₂…` in base `2` whose digits are independent and equal to `0`
with probability `p`. -/
noncomputable def biasedBinary (p : I) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ Ber((0 : Fin 2), 1, p)).map Real.ofDigits

/-- The biased binary law as the image of the law of the digits. -/
theorem biasedBinary_def (p : I) : biasedBinary p =
    (Measure.infinitePi fun _ : ℕ ↦ Ber((0 : Fin 2), 1, p)).map Real.ofDigits := by
  rw [biasedBinary]

/-- The biased binary law is a probability measure. -/
instance isProbabilityMeasure_biasedBinary : IsProbabilityMeasure (biasedBinary p) :=
  (Measure.isProbabilityMeasure_map_iff Real.continuous_ofDigits.measurable.aemeasurable).2
    inferInstance

/-- **The equation of the biased binary distribution function.** It comes from splitting off the
first digit. -/
theorem cdf_biasedBinary_eq (p : I) (x : ℝ) :
    cdf (biasedBinary p) x =
      p * cdf (biasedBinary p) (2 * x) + (1 - p) * cdf (biasedBinary p) (2 * x - 1) := by
  have h := ((isCodingMap_ofDigits one_lt_two).isSelfSimilarMeasure_map_infinitePi
    Ber((0 : Fin 2), 1, p)).measure_eq (measurableSet_Iic (a := x))
  have h0 : digitIFS one_lt_two (0 : Fin 2) ⁻¹' Iic x = Iic (2 * x) := by
    ext y; simp [div_le_iff₀, mul_comm]
  have h1 : digitIFS one_lt_two (1 : Fin 2) ⁻¹' Iic x = Iic (2 * x - 1) := by
    ext y; simp [div_le_iff₀, mul_comm, le_sub_iff_add_le]
  rw [Fin.sum_univ_two, h0, h1] at h
  simp only [cdf_eq_real, measureReal_def, biasedBinary]
  rw [h, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ← measureReal_def,
    bernoulliMeasure_real_apply_singleton_left p zero_ne_one,
    bernoulliMeasure_real_apply_singleton_right p zero_ne_one]

/-- The biased binary distribution function is zero to the left of `0`. -/
@[simp]
theorem cdf_biasedBinary_of_neg {x : ℝ} (hx : x < 0) : cdf (biasedBinary p) x = 0 :=
  Measure.cdf_eq_zero_of_ae_lt _ ((ae_map_iff Real.continuous_ofDigits.measurable.aemeasurable
    measurableSet_Ioi).2 (.of_forall fun d ↦ hx.trans_le (Real.ofDigits_nonneg d)))

/-- The biased binary distribution function is one from `1` on. -/
@[simp]
theorem cdf_biasedBinary_of_one_le {x : ℝ} (hx : 1 ≤ x) : cdf (biasedBinary p) x = 1 :=
  Measure.cdf_eq_one_of_ae_le _ ((ae_map_iff Real.continuous_ofDigits.measurable.aemeasurable
    measurableSet_Iic).2 (.of_forall fun d ↦ (Real.ofDigits_le_one d).trans hx))

/-- For `p < 1` the biased binary distribution function is zero at `0`. -/
@[simp]
theorem cdf_biasedBinary_zero (hp : p < 1) : cdf (biasedBinary p) 0 = 0 := by
  have h := cdf_biasedBinary_eq p 0
  rw [mul_zero, zero_sub, cdf_biasedBinary_of_neg neg_one_lt_zero, mul_zero, add_zero] at h
  exact (mul_left_eq_self₀.1 h.symm).resolve_left (ne_of_lt (α := ℝ) hp)

/-- Increases over intervals in the left half of `[0, 1]` come from the interval of twice the
length. -/
private theorem cdf_biasedBinary_sub_left (p : I) (n : ℕ) {a b : ℝ} (ha : a ≤ 2 ^ n)
    (hb : b ≤ 2 ^ n) :
    cdf (biasedBinary p) (b / 2 ^ (n + 1)) - cdf (biasedBinary p) (a / 2 ^ (n + 1)) =
      p * (cdf (biasedBinary p) (b / 2 ^ n) - cdf (biasedBinary p) (a / 2 ^ n)) := by
  have h {c : ℝ} (hc : c ≤ 2 ^ n) :
      cdf (biasedBinary p) (c / 2 ^ (n + 1)) = p * cdf (biasedBinary p) (c / 2 ^ n) := by
    have h0 : (1 - (p : ℝ)) * cdf (biasedBinary p) (c / 2 ^ n - 1) = 0 := by
      rcases (unitInterval.le_one p).eq_or_lt with hp | hp
      · simp [hp]
      · refine mul_eq_zero_of_right _ (le_antisymm ?_ (cdf_nonneg _ _))
        refine (monotone_cdf _ (sub_nonpos.2 ?_)).trans_eq (cdf_biasedBinary_zero hp)
        exact (div_le_one (by positivity)).2 hc
    have hc' : 2 * (c / 2 ^ (n + 1)) = c / 2 ^ n := by
      rw [pow_succ']; field_simp
    rw [cdf_biasedBinary_eq, hc', h0, add_zero]
  rw [h ha, h hb, mul_sub]

/-- Increases over intervals in the right half of `[0, 1]` come from the interval of twice the
length. -/
private theorem cdf_biasedBinary_sub_right (p : I) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cdf (biasedBinary p) ((2 ^ n + b) / 2 ^ (n + 1)) -
        cdf (biasedBinary p) ((2 ^ n + a) / 2 ^ (n + 1)) =
      (1 - p) * (cdf (biasedBinary p) (b / 2 ^ n) - cdf (biasedBinary p) (a / 2 ^ n)) := by
  have h {c : ℝ} (hc : 0 ≤ c) : cdf (biasedBinary p) ((2 ^ n + c) / 2 ^ (n + 1)) =
      p + (1 - p) * cdf (biasedBinary p) (c / 2 ^ n) := by
    have hc' : 2 * ((2 ^ n + c) / 2 ^ (n + 1)) = 1 + c / 2 ^ n := by
      rw [pow_succ']; field_simp
    rw [cdf_biasedBinary_eq, hc', add_sub_cancel_left,
      cdf_biasedBinary_of_one_le (le_add_of_nonneg_right (by positivity)), mul_one]
  rw [h ha, h hb]
  ring

/-- **The left half of a dyadic interval.** The increase of the biased binary distribution function
over the left half of `[j / 2 ^ n, (j + 1) / 2 ^ n]` is `p` times its increase over the interval. -/
theorem cdf_biasedBinary_midpoint_sub (p : I) (n j : ℕ) :
    cdf (biasedBinary p) ((j + 1 / 2) / 2 ^ n) - cdf (biasedBinary p) (j / 2 ^ n) =
      p * (cdf (biasedBinary p) ((j + 1) / 2 ^ n) - cdf (biasedBinary p) (j / 2 ^ n)) := by
  induction n generalizing j with
  | zero =>
    rcases j.eq_zero_or_pos with rfl | hj
    · simpa using cdf_biasedBinary_sub_left p 0 (a := 0) (b := 1) (by simp) (by simp)
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      simp only [pow_zero, div_one]
      rw [cdf_biasedBinary_of_one_le hj', cdf_biasedBinary_of_one_le (by linarith),
        cdf_biasedBinary_of_one_le (by linarith)]
      ring
  | succ n ih =>
    rcases lt_or_ge j (2 ^ n) with hj | hj
    · have hj' : (j : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hj
      rw [cdf_biasedBinary_sub_left p n (by linarith) (by linarith),
        cdf_biasedBinary_sub_left p n (by linarith) hj', ih]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      push_cast
      rw [add_assoc, add_assoc, cdf_biasedBinary_sub_right p n (by positivity) (by positivity),
        cdf_biasedBinary_sub_right p n (by positivity) (by positivity), ih, mul_left_comm]

/-- The increase of the biased binary distribution function over `[j / 2 ^ n, (j + 1) / 2 ^ n]` is
at most `max p (1 - p) ^ n`. -/
theorem cdf_biasedBinary_sub_le (p : I) (n j : ℕ) :
    cdf (biasedBinary p) ((j + 1) / 2 ^ n) - cdf (biasedBinary p) (j / 2 ^ n) ≤
      max (p : ℝ) (1 - p) ^ n := by
  have hp := unitInterval.nonneg p
  have hp' := unitInterval.one_sub_nonneg p
  induction n generalizing j with
  | zero => simpa using cdf_nonneg (biasedBinary p) j
  | succ n ih =>
    rw [pow_succ' (max _ _)]
    rcases lt_or_ge j (2 ^ n) with hj | hj
    · have hj' : (j : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hj
      rw [cdf_biasedBinary_sub_left p n (by linarith) hj']
      exact (mul_le_mul_of_nonneg_left (ih j) hp).trans (by gcongr; exact le_max_left _ _)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      push_cast
      rw [add_assoc, cdf_biasedBinary_sub_right p n (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left (ih i) hp').trans (by gcongr; exact le_max_right _ _)

/-- For `0 < p < 1` the biased binary law has no atoms. -/
theorem nullSingletonClass_biasedBinary (h0 : 0 < p) (h1 : p < 1) :
    NullSingletonClass (biasedBinary p) := by
  refine ⟨fun x ↦ (measureReal_eq_zero_iff).1 ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · refine measureReal_mono_null (singleton_subset_iff.2 hx : {x} ⊆ Iic 0) ?_
    rw [← cdf_eq_real, cdf_biasedBinary_zero h1]
  -- A positive point lies in a dyadic interval of every length.
  refine le_antisymm (ge_of_tendsto' (tendsto_max_one_sub_pow (K := ℝ) h0 h1) fun n ↦ ?_)
    measureReal_nonneg
  have hpos : 0 < x * 2 ^ n := by positivity
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 hpos)
  obtain ⟨hlt, hge⟩ := mem_Ioc_natCast_iff_ceil_eq.2 hj
  refine le_trans ?_ (cdf_biasedBinary_sub_le p n j)
  rw [← Measure.measureReal_Ioc_eq_cdf_sub _ (by gcongr; linarith)]
  exact measureReal_mono (singleton_subset_iff.2
    ⟨(div_lt_iff₀ (by positivity)).2 hlt, (le_div_iff₀ (by positivity)).2 hge⟩)

/-- **The binary digits of a uniform random number.** If the binary digits of a number are
independent and each is `0` or `1` with probability `1 / 2`, the number is uniformly distributed in
`[0, 1]`. -/
theorem biasedBinary_half : biasedBinary unitInterval.half = volume.restrict (Icc 0 1) := by
  have h : Ber((0 : Fin 2), 1, unitInterval.half) = uniformOn univ := by
    refine Measure.ext_of_singleton fun i ↦ ?_
    rw [Probability.uniformOn_univ_singleton]
    fin_cases i <;> simp
  rw [biasedBinary_def, h, measurePreserving_ofDigits.map_eq, restrict_Ico_eq_restrict_Icc]

/-- The binary number coded by independent tosses of a coin, with `true` read as the digit `1` and
`false` as the digit `0`, follows a biased binary law. If `true` has probability `p`, the digit `0`
has probability `1 - p`. -/
theorem map_infinitePi_bernoulliMeasure_ofDigits (p : I) :
    (Measure.infinitePi fun _ : ℕ ↦ Ber(true, false, p)).map
      (fun ω ↦ Real.ofDigits fun i ↦ cond (ω i) (1 : Fin 2) 0) = biasedBinary (σ p) := by
  have he : Ber(true, false, p).map (fun b ↦ cond b (1 : Fin 2) 0) = Ber((0 : Fin 2), 1, σ p) := by
    rw [map_bernoulliMeasure, bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_symm,
      add_comm, Bool.cond_true, Bool.cond_false]
  rw [biasedBinary_def, ← he,
    ← Measure.infinitePi_map_pi (fun _ : ℕ ↦ Ber(true, false, p))
      (f := fun _ b ↦ cond b (1 : Fin 2) 0) (fun _ ↦ .of_discrete),
    Measure.map_map Real.continuous_ofDigits.measurable (by fun_prop), Function.comp_def]

/-- The binary number coded by independent tosses of a fair coin is uniformly distributed in
`[0, 1]`. -/
theorem map_infinitePi_bernoulliMeasure_half_ofDigits :
    (Measure.infinitePi fun _ : ℕ ↦ Ber(true, false, unitInterval.half)).map
      (fun ω ↦ Real.ofDigits fun i ↦ cond (ω i) (1 : Fin 2) 0) = volume.restrict (Icc 0 1) := by
  rw [map_infinitePi_bernoulliMeasure_ofDigits, unitInterval.symm_half, biasedBinary_half]

end TauCeti
