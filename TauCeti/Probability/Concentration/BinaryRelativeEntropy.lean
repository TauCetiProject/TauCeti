/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import TauCeti.Analysis.MeanInequalities.ProdOneAdd
import TauCeti.Probability.Moments.Poisson.MGF

/-!
# Hoeffding's relative-entropy tail bounds

For `n` variables with values in `[0, 1]` whose means sum to at most `n p`, Hoeffding's bound
controls the upper tail of the sum `S` through the binary relative entropy
`klBin q p = q log (q / p) + (1 - q) log ((1 - q) / (1 - p))`:
`P(S ≥ q n) ≤ exp (-n klBin q p)` for `0 ≤ p ≤ q ≤ 1`. The lower tail is the mirror image.
The exponent is the large-deviation rate of the binomial law `Bin(n, p)`, so the bound is sharp
on the exponential scale, and it is stronger than the multiplicative Chernoff bounds and than
Hoeffding's sub-Gaussian bound `exp (-2 n (q - p)²)`.

The bound uses the variables only through a moment generating function estimate
`E exp (t S) ≤ ∏ i ∈ s, (1 + r i (e^t - 1))` for `t ≥ 0`, with `r i ≥ 0` and `∑ r i ≤ n p`. The
arithmetic–geometric mean inequality bounds the product by `(1 - p + p e^t)^n`, the moment
generating function of `Bin(n, p)`, and Chernoff's method at the optimal parameter
`e^t = q (1 - p) / (p (1 - q))` gives the bound for `0 < p < q < 1`. At `q = 1` the bound `p^n`
is a limit `t → ∞`; for `q = p`, and for `p = 0` (where `klBin q 0` takes the junk value
`(1 - q) log (1 - q) ≤ 0`), the right-hand side is at least `1`.

At the degenerate endpoint `p = 0 < q` of the upper tail, and `p = 1 > q` of the lower tail,
the relative entropy of Bernoulli`(q)` from Bernoulli`(p)` is infinite, but `klBin q p` takes its
convention value coming from `Real.log 0 = 0`, which is nonpositive. The bounds are true there
but trivial: the right-hand side is at least `1`, while for nonempty `s` the event has
probability `0` (`TauCeti.Probability.measure_sum_ge_eq_zero_of_sum_integral_nonpos` and
`TauCeti.Probability.measure_sum_le_eq_zero_of_le_sum_integral`). The relative-entropy
reading of the exponent holds for `0 < p < 1`.

Two sources of the estimate are in
`TauCeti.Probability.Moments.Poisson.MGF`: independent `[0, 1]`-valued variables with means `r i`,
and variables satisfying the Panconesi–Srinivasan condition `E ∏ i ∈ T, X i ≤ ∏ i ∈ T, r i` for
every `T ⊆ s`.

## Main statements

* `TauCeti.Probability.measureReal_ge_le_exp_klBin_of_mgf_le_prod`: the tail bound from the
  moment generating function estimate.
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_klBin`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_klBin`: Hoeffding's upper and lower
  tails for independent `[0, 1]`-valued variables.
* `TauCeti.Probability.measureReal_sum_ge_le_exp_klBin_of_cylinder`: the upper tail under the
  Panconesi–Srinivasan condition.
* `TauCeti.Probability.measure_sum_ge_eq_zero_of_sum_integral_nonpos`,
  `TauCeti.Probability.measure_sum_le_eq_zero_of_le_sum_integral`: the sharp statements at
  the degenerate endpoints `p = 0 < q` and `p = 1 > q`, where the tail is null for nonempty `s`.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30, Theorem 1 and inequality (2.1).
* R. Impagliazzo and V. Kabanets, *Constructive proofs of concentration bounds*, APPROX-RANDOM
  2010, LNCS 6302, 617–631, Theorem 1.1.
* A. Panconesi and A. Srinivasan, *Randomized distributed edge coloring via an extension of the
  Chernoff–Hoeffding bounds*, SIAM J. Comput. 26 (1997), 350–368.
* PaperLib, `PaperLib/Probability/Concentration/ChernoffKL.lean` in google-deepmind/formal-papers
  (commit `91adefe`, Apache License 2.0): a prior Lean formalization of the independent upper and
  lower tails,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv` and
  `…measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv`, by the same route through the binomial
  moment generating function bound `…mgf_sum_le_pow_one_add_mul_exp_sub_one`. It covers
  `0 < p < 1`; this file also covers the boundary cases `p ∈ {0, 1}` and the Panconesi–Srinivasan
  form.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace TauCeti.Probability

/-- The Chernoff bound `e^(-t q) (1 - p + p e^t)` for the binomial moment generating function,
at the optimal parameter `e^t = q (1 - p) / (p (1 - q))`, is `exp (-klBin q p)`. -/
private lemma exp_neg_mul_mul_one_add_mul_exp_sub_one_eq {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1) :
    exp (-log (q * (1 - p) / (p * (1 - q))) * q) *
        (1 + p * (exp (log (q * (1 - p) / (p * (1 - q)))) - 1)) = exp (-klBin q p) := by
  have hq₀ : 0 < q := hp.trans hpq
  have hp₁ : 0 < 1 - p := by linarith
  have hq₁ : 0 < 1 - q := by linarith
  have hbase : 1 + p * (q * (1 - p) / (p * (1 - q)) - 1) = exp (log ((1 - p) / (1 - q))) := by
    rw [exp_log (by positivity)]
    field_simp
    ring
  rw [exp_log (by positivity), hbase, ← exp_add, klBin_def]
  congr 1
  rw [log_div (by positivity) (by positivity), log_div hq₀.ne' hp.ne', log_div hp₁.ne' hq₁.ne',
    log_div hq₁.ne' hp₁.ne', log_mul hq₀.ne' hp₁.ne', log_mul hp.ne' hq₁.ne']
  ring

/-- **Chernoff–Hoeffding bound in relative-entropy form.** Let `S` be a real random variable
such that, for every `t ≥ 0`, `exp (t S)` is integrable and
`E exp (t S) ≤ ∏ i ∈ s, (1 + r i (e^t - 1))`, where `r i ≥ 0` and `∑ i ∈ s, r i ≤ #s p`. Then
`P(S ≥ q #s) ≤ exp (-#s klBin q p)` for `p ≤ q ≤ 1`; when `s` is nonempty the hypotheses force
`0 ≤ p`.

No finiteness of `μ` is assumed: the hypothesis at `t = 0` makes `μ` a finite measure of mass at
most `1`. -/
theorem measureReal_ge_le_exp_klBin_of_mgf_le_prod {ι : Type*} {S : Ω → ℝ} {s : Finset ι}
    {r : ι → ℝ} {p q : ℝ} (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ #s * p) (hpq : p ≤ q)
    (hq : q ≤ 1) (h : ∀ t, 0 ≤ t → Integrable (fun ω ↦ exp (t * S ω)) μ ∧
      mgf S μ t ≤ ∏ i ∈ s, (1 + r i * (exp t - 1))) :
    μ.real {ω | q * #s ≤ S ω} ≤ exp (-(#s * klBin q p)) := by
  have : IsFiniteMeasure μ :=
    (integrable_const_iff.1 (by simpa using (h 0 le_rfl).1)).resolve_left one_ne_zero
  have hmass : μ.real {ω | q * #s ≤ S ω} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans (by simpa [mgf_zero'] using (h 0 le_rfl).2)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hmass
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hp : 0 ≤ p := by nlinarith [sum_nonneg hr]
  -- The arithmetic–geometric mean inequality and Markov's inequality for `exp (t S)`.
  have key (t : ℝ) (ht : 0 ≤ t) :
      μ.real {ω | q * #s ≤ S ω} ≤ (exp (-t * q) * (1 + p * (exp t - 1))) ^ #s := by
    have hu : 0 ≤ exp t - 1 := sub_nonneg.2 (one_le_exp ht)
    have hamgm : ∏ i ∈ s, (1 + r i * (exp t - 1)) ≤ (1 + p * (exp t - 1)) ^ #s := by
      refine (Real.prod_one_add_le_one_add_div_card_pow (x := #s * (p * (exp t - 1)))
        (fun i hi ↦ by nlinarith [hr i hi]) ?_).trans_eq ?_
      · rw [← sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsum hu
      · rw [mul_div_cancel_left₀ _ hcard.ne']
    calc μ.real {ω | q * #s ≤ S ω}
        ≤ exp (-t * (q * #s)) * mgf S μ t := measure_ge_le_exp_mul_mgf _ ht (h t ht).1
      _ ≤ exp (-t * q) ^ #s * (1 + p * (exp t - 1)) ^ #s := by
          rw [← exp_natCast_mul, show (#s : ℝ) * (-t * q) = -t * (q * #s) by ring]
          exact mul_le_mul_of_nonneg_left ((h t ht).2.trans hamgm) (exp_pos _).le
      _ = (exp (-t * q) * (1 + p * (exp t - 1))) ^ #s := (mul_pow _ _ _).symm
  rcases hpq.eq_or_lt with rfl | hpq
  · simpa using hmass
  rcases hp.eq_or_lt with rfl | hp
  · -- For `p = 0` the junk value `klBin q 0 = (1 - q) log (1 - q)` is nonpositive.
    refine hmass.trans (one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      ?_)))
    rw [klBin_zero_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (log_nonpos (by linarith) (by linarith))
  rcases hq.eq_or_lt with rfl | hq
  · -- For `q = 1` the bound `((1 - p) e^(-t) + p)^#s` tends to `p^#s` as `t → ∞`.
    rw [klBin_one_left, show -(#s * -log p) = (#s : ℝ) * log p by ring, exp_natCast_mul,
      exp_log hp]
    have hlim : Tendsto (fun t ↦ ((1 - p) * exp (-t) + p) ^ #s) atTop (𝓝 (p ^ #s)) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - p)).add_const p).pow #s
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht ↦ (key t ht).trans_eq ?_⟩)
    congr 1
    rw [mul_one, exp_neg]
    field_simp
    ring
  · -- For `0 < p < q < 1`, evaluate the Chernoff bound at `e^t = q (1 - p) / (p (1 - q))`.
    rw [neg_mul_eq_mul_neg, exp_natCast_mul,
      ← exp_neg_mul_mul_one_add_mul_exp_sub_one_eq hp hpq hq]
    refine key _ (log_nonneg ((one_le_div (by nlinarith)).2 ?_))
    nlinarith

/-- **Hoeffding's relative-entropy bound under the Panconesi–Srinivasan condition.** Let `X i`,
`i ∈ s`, be variables with values in `[0, 1]` almost surely under a finite measure, not
necessarily independent, such that `E ∏ i ∈ T, X i ≤ ∏ i ∈ T, r i` for every `T ⊆ s`, and
`∑ i ∈ s, r i ≤ #s p`. Then for `p ≤ q ≤ 1`,
`P(∑ i ∈ s, X i ≥ q #s) ≤ exp (-#s klBin q p)`. -/
theorem measureReal_sum_ge_le_exp_klBin_of_cylinder [IsFiniteMeasure μ] {ι : Type*}
    {X : ι → Ω → ℝ} {s : Finset ι} {r : ι → ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hcyl : ∀ T ⊆ s, ∫ ω, ∏ i ∈ T, X i ω ∂μ ≤ ∏ i ∈ T, r i) {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1)
    (hsum : ∑ i ∈ s, r i ≤ #s * p) :
    μ.real {ω | q * #s ≤ ∑ i ∈ s, X i ω} ≤ exp (-(#s * klBin q p)) := by
  -- The condition at `T = {i}` gives `0 ≤ E X i ≤ r i`.
  have hr (i : ι) (hi : i ∈ s) : 0 ≤ r i :=
    (integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)).trans
      (by simpa only [prod_singleton] using hcyl {i} (singleton_subset_iff.2 hi))
  exact measureReal_ge_le_exp_klBin_of_mgf_le_prod hr hsum hpq hq
    (mgf_sum_le_prod_of_cylinder hX h01 hcyl).1

end TauCeti.Probability

open TauCeti TauCeti.Probability

/-- The means of `1 - X i` under a probability measure are `1` minus the means of `X i`. -/
private lemma sum_integral_one_sub [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ}
    {s : Finset ι} (hX : ∀ i ∈ s, Integrable (X i) μ) :
    ∑ i ∈ s, ∫ ω, (1 - X i ω) ∂μ = #s - ∑ i ∈ s, ∫ ω, X i ω ∂μ := by
  have hint (i : ι) (hi : i ∈ s) : ∫ ω, (1 - X i ω) ∂μ = 1 - ∫ ω, X i ω ∂μ := by
    rw [integral_sub (integrable_const 1) (hX i hi), integral_const, probReal_univ, one_smul]
  rw [sum_congr rfl hint, sum_sub_distrib, sum_const, nsmul_one]

/-- **Hoeffding's relative-entropy bound, upper tail.** Let `X i`, `i ∈ s`, be independent with
values in `[0, 1]` almost surely, and suppose their means sum to at most `#s p`. Then for
`p ≤ q ≤ 1`, `P(∑ i ∈ s, X i ≥ q #s) ≤ exp (-#s klBin q p)`.

At the degenerate endpoint `p = 0 < q` the relative entropy of Bernoulli`(q)` from Bernoulli`(0)`
is infinite, but `klBin q 0 = (1 - q) log (1 - q) ≤ 0` is the convention value coming from
`Real.log 0 = 0`. The bound is then at least `1` and says nothing, while the event has
probability `0` for nonempty `s`
(`TauCeti.Probability.measure_sum_ge_eq_zero_of_sum_integral_nonpos`). -/
theorem ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_klBin {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ #s * p) :
    μ.real {ω | q * #s ≤ ∑ i ∈ s, X i ω} ≤ exp (-(#s * klBin q p)) :=
  measureReal_ge_le_exp_klBin_of_mgf_le_prod
    (fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)) hmean hpq hq
    fun t _ ↦ (h_indep.mgf_sum_le_prod_of_mem_Icc hX h01).1 t

/-- **Hoeffding's relative-entropy bound, lower tail.** Let `X i`, `i ∈ s`, be independent with
values in `[0, 1]` almost surely, and suppose their means sum to at least `#s p`. Then for
`0 ≤ q ≤ p`, `P(∑ i ∈ s, X i ≤ q #s) ≤ exp (-#s klBin q p)`.

At the degenerate endpoint `p = 1 > q` the relative entropy of Bernoulli`(q)` from Bernoulli`(1)`
is infinite, but `klBin q 1 = q log q ≤ 0` is the convention value coming from `Real.log 0 = 0`.
The bound is then at least `1` and says nothing, while for nonempty `s` the event has
probability `0` (`TauCeti.Probability.measure_sum_le_eq_zero_of_le_sum_integral`). -/
theorem ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_klBin {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hmean : #s * p ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ q * #s} ≤ exp (-(#s * klBin q p)) := by
  have := h_indep.isProbabilityMeasure
  -- Apply the upper tail to the variables `1 - X i`, with parameters `1 - p ≤ 1 - q`.
  have hsum (ω : Ω) : ∑ i ∈ s, (1 - X i ω) = #s - ∑ i ∈ s, X i ω := by
    simp [sum_sub_distrib]
  have hmean' : ∑ i ∈ s, ∫ ω, (1 - X i ω) ∂μ ≤ #s * (1 - p) := by
    rw [sum_integral_one_sub fun i hi ↦ Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)]
    linarith
  have h_indep' : iIndepFun (fun i ω ↦ 1 - X i ω) μ :=
    h_indep.comp (fun _ x ↦ 1 - x) fun _ ↦ measurable_const.sub measurable_id
  have h := h_indep'.measureReal_sum_ge_le_exp_klBin (p := 1 - p) (q := 1 - q)
    (fun i hi ↦ (hX i hi).const_sub 1)
    (fun i hi ↦ (h01 i hi).mono fun _ hω ↦ ⟨by linarith [hω.2], by linarith [hω.1]⟩)
    (by linarith) (by linarith) hmean'
  rw [klBin_one_sub_one_sub] at h
  refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans h
  rw [hsum]
  linarith

/-- **The upper tail is null at the degenerate endpoint `p = 0 < q`.** If `X i`, `i ∈ s`, are
integrable, almost surely nonnegative variables whose means sum to at most `0 = #s p` with
`p = 0`, then the event `∑ i ∈ s, X i ≥ c` is null for every `0 < c`, in particular for
`c = q #s` with `0 < q` and `s` nonempty. By contrast the bound of
`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_klBin` is only
`exp (-(#s klBin q 0)) ≥ 1` there, because `klBin q 0` is the junk value
`(1 - q) log (1 - q) ≤ 0`. -/
theorem TauCeti.Probability.measure_sum_ge_eq_zero_of_sum_integral_nonpos
    {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι} (hX : ∀ i ∈ s, Integrable (X i) μ)
    (h0 : ∀ i ∈ s, 0 ≤ᵐ[μ] X i) (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ 0) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ ∑ i ∈ s, X i ω} = 0 := by
  have hnn (i : ι) (hi : i ∈ s) : 0 ≤ ∫ ω, X i ω ∂μ := integral_nonneg_of_ae (h0 i hi)
  have hzero (i : ι) (hi : i ∈ s) : ∫ ω, X i ω ∂μ = 0 :=
    (sum_eq_zero_iff_of_nonneg hnn).1 (hmean.antisymm (sum_nonneg hnn)) i hi
  have hae : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = 0 := by
    rw [eventually_all_finset]
    exact fun i hi ↦ (integral_eq_zero_iff_of_nonneg_ae (h0 i hi) (hX i hi)).1 (hzero i hi)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hae] with ω hω
  rw [sum_eq_zero hω]
  exact not_le.2 hc

/-- **The lower tail is null at the degenerate endpoint `p = 1 > q`.** If `X i`, `i ∈ s`, are
variables that are at most `1` almost surely under a probability measure, whose means
sum to at least `#s = #s p` with `p = 1`, then the event `∑ i ∈ s, X i ≤ c` is null for every
`c < #s`, in particular for `c = q #s` with `q < 1` and `s` nonempty. By contrast the bound of
`ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_klBin` is only
`exp (-(#s klBin q 1)) ≥ 1` there, because `klBin q 1` is the junk value `q log q ≤ 0`. -/
theorem TauCeti.Probability.measure_sum_le_eq_zero_of_le_sum_integral
    [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι}
    (h1 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ 1) (hmean : #s ≤ ∑ i ∈ s, ∫ ω, X i ω ∂μ) {c : ℝ}
    (hc : c < #s) : μ {ω | ∑ i ∈ s, X i ω ≤ c} = 0 := by
  -- Each `X i` is integrable: a non-integrable one has integral `0`, which would force
  -- `∑ ∫ X i < #s` since every mean is at most `1`.
  have hX (i : ι) (hi : i ∈ s) : Integrable (X i) μ := by
    by_contra hni
    have hle (j : ι) (hj : j ∈ s) : ∫ ω, X j ω ∂μ ≤ 1 := by
      by_cases hj' : Integrable (X j) μ
      · simpa using integral_mono_ae hj' (integrable_const 1) (h1 j hj)
      · rw [integral_undef hj']; exact zero_le_one
    have hlt : ∑ j ∈ s, ∫ ω, X j ω ∂μ < ∑ _j ∈ s, (1 : ℝ) :=
      sum_lt_sum hle ⟨i, hi, by rw [integral_undef hni]; exact zero_lt_one⟩
    simp at hlt
    linarith
  -- Apply the upper-tail statement to the variables `1 - X i`.
  have h := TauCeti.Probability.measure_sum_ge_eq_zero_of_sum_integral_nonpos
    (X := fun i ω ↦ 1 - X i ω) (fun i hi ↦ (integrable_const 1).sub (hX i hi))
    (fun i hi ↦ (h1 i hi).mono fun _ hω ↦ sub_nonneg.2 hω)
    (by rw [sum_integral_one_sub hX]; linarith) (sub_pos.2 hc)
  refine measure_mono_null (fun ω hω ↦ ?_) h
  have hsum : ∑ i ∈ s, (1 - X i ω) = #s - ∑ i ∈ s, X i ω := by simp [sum_sub_distrib]
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hsum]
  linarith
