/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Moments.KolmogorovExponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.NatFactorial
import TauCeti.Probability.Distributions.Bernoulli.Support
import TauCeti.Probability.Independence.Sign
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# Moderate deviations for signs and biased coins

We apply `ProbabilityTheory.iIndepFun.kolmogorov_lower_exponential_bound` to the strict upper
tail at `x = 50 000 000` of two sums. Write `B` for the variance of the sum and `M` for the
common bound on the absolute values of the centred summands. In both cases `x M / B = 1 / 5000`,
but the values of `λ = x² / B` differ.

* For 250 billion independent random signs, `λ = 10000` and the tail exceeds `exp (-9855.77)`.
* For 2.5 trillion independent Bernoulli trials with success probability `1 / 10`, centred by
  subtracting their means, `λ = 100000 / 9` and the tail exceeds `exp (-10703.18)`.

For these two sums we enclose the magnitude of the exponent in the lower bound,
`λ (1 + ε) / 2`, to within one hundredth. The actual probabilities may be much larger.

We also compare the two exponents in the last step of Kolmogorov's argument at a point
where the error exceeds one. Finally we check how the bound fails at two extreme thresholds.
For 100 signs we use symmetry and
`ProbabilityTheory.iIndepFun.measureReal_rademacher_sum_eq_zero_eq_centralBinom_div`
to enclose the tail probability for thresholds from zero to `0.1`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Math. Ann. 101 (1929),
  126–135, Hilfssatz IV, pp. 128–131.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open TauCeti.Probability

namespace TauCeti.Examples.KolmogorovExponential

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- In both examples the logarithmic term already exceeds the lower endpoint.
For the upper endpoint we also check the common contribution from `x M / B = 1 / 5000`. -/
private theorem error_mem_Ioc {l a b : ℝ} (hb : 0 ≤ b)
    (hlo : (a / 32) ^ 2 < log l / l) (hhi : log l / l ≤ (b / 32) ^ 2)
    (hw : 1 / 5000 ≤ (b / 64) ^ 2) :
    kolmogorovEpsilon (1 / 5000) l ∈ Set.Ioc a b := by
  refine ⟨lt_of_not_ge fun h ↦ ?_, (kolmogorovEpsilon_le_iff hb).2 ⟨hhi, hw⟩⟩
  have ha := (kolmogorovEpsilon_nonneg _ _).trans h
  exact hlo.not_ge ((kolmogorovEpsilon_le_iff ha).1 h).1

/-! ### Random signs -/

/-- The explicit error for the sign sum lies between `0.971153` and `0.971154`. -/
private theorem sign_error :
    kolmogorovEpsilon (1 / 5000) 10000 ∈ Set.Ioc 0.971153 0.971154 := by
  have hlog : log 10000 = 4 * (log 2 + log 5) := by
    rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, log_pow, log_ten_eq]
    norm_num
  refine error_mem_Ioc (by norm_num) ?_ ?_ (by norm_num)
  · rw [hlog]
    linarith [log_two_gt_d9, log_five_gt_d9]
  · rw [hlog]
    linarith [log_two_lt_d9, log_five_lt_d9]

/-- At one hundred standard deviations the magnitude of the exponent in Kolmogorov's
lower bound is between `9855.76` and `9855.77`. -/
example : 5000 * (1 + kolmogorovEpsilon (1 / 5000) 10000) ∈ Set.Ioc 9855.76 9855.77 :=
  ⟨by linarith [sign_error.1], by linarith [sign_error.2]⟩

/-- The sum of 250 billion independent signs exceeds 50 million with probability greater
than `exp (-9855.77)`. -/
theorem exp_lt_measureReal_sum_rademacher {X : Fin 250000000000 → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) (hindep : iIndepFun X P) :
    exp (-9855.77) < P.real {ω | 50000000 < ∑ i, X i ω} := by
  have hB : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 250000000000 := by
    norm_num [fun i ↦ (hX i).integral_pow_rademacherMeasure 2]
  have hε : kolmogorovEpsilon (50000000 * 1 / 250000000000)
      (50000000 ^ 2 / 250000000000) ≤ 0.971154 := by
    have h := sign_error.2
    norm_num at h ⊢
    exact h
  refine lt_of_le_of_lt (exp_le_exp.mpr ?_) (hindep.kolmogorov_lower_exponential_bound
    (fun i _ ↦ (hX i).aemeasurable) (fun i _ ↦ (hX i).integral_rademacherMeasure)
    (fun i _ ↦ ?_) hB (by norm_num : (0 : ℝ) < 50000000) (by norm_num) (hε.trans (by norm_num)))
  · linarith
  · simpa only [Real.norm_eq_abs] using (hX _).ae_norm_eq_one_of_rademacherMeasure.mono
      (fun _ h ↦ h.le)

/-! ### Biased coins -/

/-- The explicit error for the centred Bernoulli sum lies between `0.926571` and `0.926572`. -/
private theorem coin_error :
    kolmogorovEpsilon (1 / 5000) (100000 / 9) ∈ Set.Ioc 0.926571 0.926572 := by
  have hlog : log (100000 / 9) = 5 * (log 2 + log 5) - 2 * log 3 := by
    rw [← log_ten_eq, log_div (by norm_num) (by norm_num)]
    rw [show (100000 : ℝ) = 10 ^ 5 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
      log_pow, log_pow]
    norm_num
  refine error_mem_Ioc (by norm_num) ?_ ?_ (by norm_num)
  · rw [hlog]
    linarith [log_two_gt_d9, log_five_gt_d9, log_three_lt_d9]
  · rw [hlog]
    linarith [log_two_lt_d9, log_five_lt_d9, log_three_gt_d9]

/-- The magnitude of the exponent for the centred Bernoulli sum is between `10703.17`
and `10703.18`. -/
example : 50000 / 9 * (1 + kolmogorovEpsilon (1 / 5000) (100000 / 9)) ∈
    Set.Ioc 10703.17 10703.18 :=
  ⟨by linarith [coin_error.1], by linarith [coin_error.2]⟩

/-- In 2.5 trillion independent trials with success probability `1 / 10`, the probability of
more than 50 million successes above the mean exceeds `exp (-10703.18)`. -/
theorem exp_lt_measureReal_sum_centered_bernoulli {X : Fin 2500000000000 → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨1 / 10, by constructor <;> norm_num⟩) P)
    (hindep : iIndepFun X P) :
    exp (-10703.18) < P.real {ω | 50000000 < ∑ i, (X i ω - 1 / 10)} := by
  let Y := fun i ω ↦ X i ω - 1 / 10
  have hY : iIndepFun Y P := hindep.comp (fun _ x ↦ x - 1 / 10) (fun _ ↦ by fun_prop)
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmean (i) : ∫ ω, Y i ω ∂P = 0 := by
    have hi := (hX i).integrable (integrable_bernoulliMeasure _ _ _ id)
    simp only [Y]
    rw [integral_sub hi (integrable_const _), integral_of_hasLaw_bernoulliMeasure (hX i)]
    norm_num
  have hbound (i) : ∀ᵐ ω ∂P, |Y i ω| ≤ 9 / 10 := by
    filter_upwards [(hX i).ae_eq_or_eq_of_bernoulliMeasure] with ω hω
    rcases hω with h | h <;> norm_num [Y, h]
  have hsq (i) : ∫ ω, Y i ω ^ 2 ∂P = 9 / 100 := by
    have hv := variance_of_hasLaw_bernoulliMeasure (hX i)
    rw [variance_eq_integral (hX i).aemeasurable, integral_of_hasLaw_bernoulliMeasure (hX i)] at hv
    norm_num [Y] at hv ⊢
    exact hv
  have hB : ∑ i, ∫ ω, Y i ω ^ 2 ∂P = 225000000000 := by norm_num [hsq]
  have hε : kolmogorovEpsilon (50000000 * (9 / 10) / 225000000000)
      (50000000 ^ 2 / 225000000000) ≤ 0.926572 := by
    have h := coin_error.2
    norm_num at h ⊢
    exact h
  refine lt_of_le_of_lt (exp_le_exp.mpr ?_) (hY.kolmogorov_lower_exponential_bound
    (fun i _ ↦ (hX i).aemeasurable.sub_const _) (fun i _ ↦ hmean i)
    (fun i _ ↦ hbound i) hB (by norm_num : (0 : ℝ) < 50000000) (by norm_num)
    (hε.trans (by norm_num)))
  linarith

/-! ### Thresholds outside the moderate-deviation range -/

/-- For 40 million signs at `x = 150000`, Kolmogorov's original cutoffs on `x M / B`
and `x² / B` hold. But the magnitude of the exponent before his final comparison exceeds
`3198.9`, while the desired one is below `1383.6`. This tests the comparison on p. 131,
leaving the actual tail probability undecided. -/
example :
    let w : ℝ := 150000 / 40000000
    let l : ℝ := 150000 ^ 2 / 40000000
    let ε := kolmogorovEpsilon w l
    let δ := ε / 8
    w < 1 / 256 ∧ 512 < l ∧ ε ∈ Set.Ioo 1 4 ∧
      l / 2 * (1 + ε) ∈ Set.Ioo 1383.5 1383.6 ∧
      l / 2 * (1 + 4 * δ) / (1 - δ) ^ 2 ∈ Set.Ioo 3198.9 3199 := by
  have hlog : log (150000 ^ 2 / 40000000) ≤ 7 := by
    calc
      _ ≤ log (2 ^ 10) := log_le_log (by norm_num) (by norm_num)
      _ ≤ 7 := by rw [log_pow]; norm_num; linarith [log_two_lt_d9]
  have he : kolmogorovEpsilon (150000 / 40000000) (150000 ^ 2 / 40000000) ∈
      Set.Ioc 3.91918 3.91919 := by
    rw [Set.mem_Ioc, ← not_le, kolmogorovEpsilon_le_iff (by norm_num),
      kolmogorovEpsilon_le_iff (by norm_num)]
    exact ⟨fun h ↦ (by norm_num : ¬ (150000 : ℝ) / 40000000 ≤ (3.91918 / 64) ^ 2) h.2,
      by linarith, by norm_num⟩
  dsimp only
  set ε := kolmogorovEpsilon _ _
  obtain ⟨hlo, hhi⟩ := he
  have hd : 0 < (1 - ε / 8) ^ 2 := pow_pos (by linarith) _
  refine ⟨by norm_num, by norm_num, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, (lt_div_iff₀ hd).2 ?_, (div_lt_iff₀ hd).2 ?_⟩
  · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ε / 8)
      (by linarith : 1 - ε / 8 ≤ 1 - 3.91918 / 8) 2]
  · nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 3.91919 / 8)
      (by linarith : 1 - 3.91919 / 8 ≤ 1 - ε / 8) 2]

/-- By symmetry, the positive half of the distribution of the sign sum has half the mass
left over after removing the central binomial atom. -/
private theorem hundred_signs_pos {X : Fin 100 → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) (hindep : iIndepFun X P) :
    P.real {ω | 0 < ∑ i, X i ω} ∈ Set.Ioo 0.4602 0.4603 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S := fun ω ↦ ∑ i, X i ω
  have hsymm : IdentDistrib (fun ω ↦ -S ω) S P P :=
    hindep.identDistrib_neg_finsetSum univ fun i _ ↦
      ((Measure.measurePreserving_neg rademacherMeasure).comp_hasLaw (hX i)).identDistrib (hX i)
  have hsplit : (P.map S).real (Set.Iio 0) + (P.map S).real (Set.Ioi 0) =
      1 - (P.map S).real {0} := by
    rw [← measureReal_union (Set.disjoint_left.2 fun _ h h' ↦ lt_asymm h h')
      measurableSet_Ioi, Set.Iio_union_Ioi, probReal_compl_eq_one_sub (measurableSet_singleton _)]
  have hneg : (P.map S).real (Set.Iio 0) = (P.map S).real (Set.Ioi 0) := by
    conv_rhs => rw [← hsymm.map_eq]
    rw [map_measureReal_apply_of_aemeasurable hsymm.aemeasurable_snd measurableSet_Iio,
      map_measureReal_apply_of_aemeasurable hsymm.aemeasurable_fst measurableSet_Ioi]
    simp [Set.preimage]
  rw [hneg] at hsplit
  have hzero := hindep.measureReal_rademacher_sum_eq_zero_eq_centralBinom_div (k := 50) hX
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by decide)] at hzero
  norm_num at hzero
  simp only [map_measureReal_apply_of_aemeasurable hsymm.aemeasurable_snd measurableSet_Ioi,
    map_measureReal_apply_of_aemeasurable hsymm.aemeasurable_snd (measurableSet_singleton _),
    Set.preimage, Set.mem_Ioi, Set.mem_singleton_iff, S] at hsplit
  constructor <;> linarith

/-- For 100 signs and `0 ≤ x ≤ 0.1`, the actual upper tail is between `0.4602` and `0.4603`,
whereas the proposed lower bound exceeds `0.9998`. Taking `x = 0.01` even keeps the error
at most one, so the condition on `x² / B` cannot simply be omitted. -/
theorem measureReal_sum_rademacher_mem_Ioo_and_lt_exp {X : Fin 100 → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) rademacherMeasure P) (hindep : iIndepFun X P)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.1) :
    P.real {ω | x < ∑ i, X i ω} ∈ Set.Ioo 0.4602 0.4603 ∧
      0.9998 < exp (-(x ^ 2 / 200) * (1 + kolmogorovEpsilon (x / 100) (x ^ 2 / 100))) := by
  constructor
  · -- The sum is integer valued, so the tail is constant between zero and one.
    have h : ∀ᵐ ω ∂P, ∀ i, (⌊X i ω⌋ : ℝ) = X i ω := ae_all_iff.2 fun i ↦
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hX i).map_eq).mono fun ω hω ↦ by
        rcases hω with h | h <;> norm_num [h]
    have heq : {ω | x < ∑ i, X i ω} =ᵐ[P] {ω | 0 < ∑ i, X i ω} := by
      refine Filter.eventuallyEqSet_iff.2 (h.mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq]
      refine ⟨hx.trans_lt, fun hp ↦ ?_⟩
      have hsum : ((∑ i, ⌊X i ω⌋ : ℤ) : ℝ) = ∑ i, X i ω := by simp [hω]
      rw [← hsum] at hp ⊢
      have hint : 0 < ∑ i, ⌊X i ω⌋ := by exact_mod_cast hp
      exact lt_of_lt_of_le (by linarith : x < 1)
        (by exact_mod_cast (show 1 ≤ ∑ i, ⌊X i ω⌋ by omega))
    rw [measureReal_congr heq]
    exact hundred_signs_pos hX hindep
  · have hsq : x ^ 2 ≤ 0.01 := by nlinarith
    have hε : kolmogorovEpsilon (x / 100) (x ^ 2 / 100) ≤ 2.1 := by
      rw [kolmogorovEpsilon_le_iff (by norm_num)]
      have hlog := log_nonpos (by positivity : 0 ≤ x ^ 2 / 100) (by linarith)
      exact ⟨(div_nonpos_of_nonpos_of_nonneg hlog (by positivity)).trans (by norm_num),
        by linarith⟩
    refine lt_of_lt_of_le ?_ (add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left hε (sq_nonneg x)]

/-- At `x = 0.01` in the preceding example both the error and `x M / B` meet their cutoffs. -/
example : kolmogorovEpsilon (0.01 / 100) (0.01 ^ 2 / 100) ≤ 1 ∧
    (0.01 : ℝ) / 100 < 1 / 256 := by
  rw [kolmogorovEpsilon_le_iff zero_le_one]
  have hlog := log_nonpos (by norm_num : (0 : ℝ) ≤ 0.01 ^ 2 / 100) (by norm_num)
  exact ⟨⟨(div_nonpos_of_nonpos_of_nonneg hlog (by positivity)).trans (by norm_num),
    by norm_num⟩, by norm_num⟩

/-- At the other extreme, for one sign and `x = 30`, the ratio `x² / B = 900` is large but
`x M / B = 30`. The actual tail vanishes while the exponential expression is positive. -/
example {X : Ω → ℝ} (hX : HasLaw X rademacherMeasure P) :
    P.real {ω | 30 < X ω} = 0 ∧
      0 < exp (-450 * (1 + kolmogorovEpsilon 30 900)) := by
  refine ⟨?_, exp_pos _⟩
  rw [hX.measureReal_eq (p := fun x ↦ 30 < x) measurableSet_Ioi, measureReal_def]
  norm_num [rademacherMeasure_apply, Set.indicator]

end TauCeti.Examples.KolmogorovExponential
