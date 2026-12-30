/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Approximation.Poisson.ChenStein
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Approximation.Poisson.Mixture
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Measurability
import TauCeti.Probability.Distributions.Binomial.Mixture

/-!
# Examples of Poisson approximation for mixtures of independent indicators

* Four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each. The mean number
  of heads is `3/5`, and its law is within `2 (1 - e^(-3/5)) / 5 < 0.181` of `Po(3/5)`.
  The distance itself is `4517/5000 - (39/25) e^(-3/5)`, which is `0.0473` to four decimal places.
* Two equal fair indicators, that is, two tosses of a coin whose bias is `0` or `1`, with
  probability `1/2` each. Their number of heads is `0` or `2`, and the bound is `2 (1 - e^(-1))`.
  Here the dependence is as strong as possible, and the bound is far from small.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal unitInterval

namespace TauCeti.Examples.PoissonMixture

/-- `e^(-3/5)` to six decimal places. -/
private theorem abs_exp_neg_three_fifths_sub_lt :
    |Real.exp (-(3 / 5)) - 0.548812| < 0.000001 := by
  have h := Real.exp_bound (x := -(3 / 5)) (by norm_num [abs_of_pos]) (n := 9) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- The mixed binomial law of a coin whose bias is `a` or `b` with probability `1/2` each. -/
private theorem tvDist_two_point_le (a b : I) (n : ℕ) {m : ℝ≥0} (hm : ((a : ℝ) + b) / 2 = m) :
    tvDist ((bernoulliMeasure a b unitInterval.half).bind fun q ↦ binomial n q)
      (poissonMeasure (n * m)) ≤
      2 * (1 - Real.exp (-(n * m))) * ((n - 1) * (((a : ℝ) - b) ^ 2 / 4) / m + m) := by
  have h := tvDist_bind_binomial_le (π := bernoulliMeasure a b unitInterval.half) (q := id)
    aemeasurable_id (m := m) (by
      rw [integral_bernoulliMeasure, ← hm]
      simp only [unitInterval.coe_half, id_eq, smul_eq_mul]
      ring) n
  rw [TauCeti.Probability.variance_bernoulliMeasure] at h
  refine h.trans_eq ?_
  simp only [unitInterval.coe_half, id_eq]
  ring

/-- Four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each: the law of the
number of heads is within `0.181` of `Po(3/5)`. -/
theorem tvDist_four_tosses_lt (a b : I) (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    tvDist ((bernoulliMeasure a b unitInterval.half).bind fun q ↦ binomial 4 q)
      (poissonMeasure (3 / 5)) < 0.181 := by
  have h := tvDist_two_point_le a b 4 (m := 3 / 20) (by rw [ha, hb]; norm_num)
  have hrate : ((4 : ℕ) * (3 / 20) : ℝ≥0) = 3 / 5 := by ext; norm_num
  rw [hrate, ha, hb] at h
  refine h.trans_lt ?_
  have hexp := (abs_lt.1 abs_exp_neg_three_fifths_sub_lt).1
  push_cast
  norm_num at hexp ⊢
  linarith

/-- Four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each, have mean
number of heads `3/5`. -/
theorem intensity_mixture {a b : I} (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    intensity ((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q) = 3 / 5 := by
  ext
  rw [coe_intensity_bind_pi_bernoulliMeasure (p := fun q _ ↦ q) fun _ ↦ aemeasurable_id]
  simp only [integral_bernoulliMeasure, unitInterval.coe_half, ha, hb]
  norm_num

/-- For four tosses of a coin whose bias is `1/10` or `1/5`, with probability `1/2` each, the total
variation distance of the law of the number of heads from the Poisson law with the same mean `3/5`
is `4517/5000 - (39/25) e^(-3/5)`. -/
theorem tvDist_mixture_eq {a b : I} (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    tvDist (((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q).map occurrences)
      (poissonMeasure (3 / 5)) = 4517 / 5000 - 39 / 25 * Real.exp (-(3 / 5)) := by
  have hP (k : ℕ) : (poissonMeasure (3 / 5)).real {k} =
      Real.exp (-(3 / 5)) * (3 / 5) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_three_fifths_sub_lt
  have hm : Measurable fun q : I ↦ binomial 4 q := by fun_prop
  have hM (k : ℕ) :
      ((bernoulliMeasure a b unitInterval.half).bind fun q ↦ binomial 4 q).real {k} =
        ((4 : ℕ).choose k * (1 / 10) ^ k * (1 - 1 / 10) ^ (4 - k) +
          (4 : ℕ).choose k * (1 / 5) ^ k * (1 - 1 / 5) ^ (4 - k)) / 2 := by
    rw [bind_binomial_real_singleton (q := fun q ↦ q) aemeasurable_id, integral_bernoulliMeasure,
      unitInterval.coe_half, smul_eq_mul, smul_eq_mul, ha, hb]
    ring
  have hprob : IsProbabilityMeasure
      ((bernoulliMeasure a b unitInterval.half).bind fun q ↦ binomial 4 q) :=
    isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  -- the count has the larger mass exactly at `1` and `2`
  have hset : ({1, 2} : Set ℕ) = (({1, 2} : Finset ℕ) : Set ℕ) := by simp
  rw [map_occurrences_bind_pi_bernoulliMeasure (q := fun q ↦ q) aemeasurable_id,
    tvDist_eq_two_mul_measureReal_sub_of_forall_singleton_le (by simp) (s := {1, 2}) ?_ ?_,
    hset, ← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  · simp only [hM, hP]
    norm_num [Nat.choose, Nat.factorial]
    ring
  · rintro x (rfl | rfl) <;>
    simp only [hM, hP] <;>
    norm_num [Nat.choose, Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro x hx
    rw [hM]
    match x, hx with
    | 0, _ | 3, _ | 4, _ =>
      rw [hP]
      norm_num [Nat.choose, Nat.factorial] at hlo hhi ⊢
      linarith
    | 1, hx | 2, hx => simp at hx
    | x + 5, _ =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- The distance `4517/5000 - (39/25) e^(-3/5)` is `0.0473`, to four decimal places. -/
theorem abs_tvDist_mixture_sub_lt {a b : I} (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5) :
    |tvDist (((bernoulliMeasure a b unitInterval.half).bind fun q ↦
      Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false q).map occurrences)
      (poissonMeasure (3 / 5)) - 0.0473| < 0.00005 := by
  rw [tvDist_mixture_eq ha hb]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 abs_exp_neg_three_fifths_sub_lt
  rw [abs_lt]
  constructor <;> linarith

/-- Two equal fair indicators: their number of successes is `0` or `2` with probability `1/2` each,
and its law is within `2 (1 - e^(-1))` of `Po(1)`. -/
theorem tvDist_two_equal_indicators_le :
    tvDist (bernoulliMeasure 2 0 unitInterval.half) (poissonMeasure 1) ≤
      2 * (1 - Real.exp (-1)) := by
  have h := tvDist_two_point_le 1 0 2 (m := 1 / 2) (by norm_num)
  have hrate : ((2 : ℕ) * (1 / 2) : ℝ≥0) = 1 := by ext; norm_num
  have hlaw : ((bernoulliMeasure (1 : I) 0 unitInterval.half).bind fun q ↦ binomial 2 q) =
      bernoulliMeasure 2 0 unitInterval.half := by
    have hmeas : Measurable fun q : I ↦ binomial 2 q := by fun_prop
    ext s hs
    rw [Measure.bind_apply hs hmeas.aemeasurable, lintegral_bernoulliMeasure]
    simp [bernoulliMeasure_def]
  rw [hrate, hlaw] at h
  refine h.trans_eq ?_
  norm_num

end TauCeti.Examples.PoissonMixture
