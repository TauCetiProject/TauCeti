/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Ruin.ExponentialMartingale

/-!
# The maximal Chernoff bound for independent sums

Let `X 0, X 1, …` be independent real random variables and
`S k = TauCeti.Probability.partialSum X k = ∑ i < k, X i` their partial sums. For `t ≥ 0`,
the process `exp (t S k) / ∏ i < k, E[exp (t X i)]` is a mean-one martingale for the natural
filtration of the walk (`TauCeti.Probability.martingale_exp_mul_sum_div_prod_mgf`), so Doob's
maximal inequality bounds the probability that some partial sum `S k`, `k ≤ n`, reaches `ε` by
`exp (-t ε)` times any bound `B` on the partial products `∏ i < k, E[exp (t X i)]`, `k ≤ n`.
When every factor is at most `1`, as for the increments in Lundberg's inequality, one may take
`B = 1`. When every factor is at least `1`, as by Jensen's inequality for summands with
`E[X i] ≥ 0`, the products increase, and the bound is the Chernoff bound for the last partial sum
alone: `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]`. Apart from the independence of the
whole family, this maximal Chernoff bound constrains only the summands `X i` with `i < n`: the
others need not even be measurable.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_exp_mul_of_prod_mgf_le`:
  Doob's inequality for the exponential martingale,
  `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) B` when `∏ i < k, E[exp (t X i)] ≤ B` for all `k ≤ n`;
* `ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_exp_mul_mgf`: the maximal
  Chernoff bound `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]` for `t ≥ 0` and
  `E[exp (t X i)] ≥ 1`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135, §2, pp. 132–133, where his Hilfssatz V plays the role of Doob's maximal inequality.
-/

public section

open MeasureTheory ProbabilityTheory Real
open TauCeti.Probability (partialSum partialSum_apply)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace ProbabilityTheory.iIndepFun

variable {X : ℕ → Ω → ℝ}

/-- **Doob's inequality for the exponential martingale of an independent sum.** Let `X` be a
measurable independent family with every `exp (t X i)` integrable, where `0 ≤ t`, and let
`B` bound the partial products `∏ i < k, E[exp (t X i)]` for `k ≤ n`. Then the probability that
some partial sum `S k` with `k ≤ n` reaches `ε` is at most `exp (-t ε) B`. This is Doob's maximal
inequality for the mean-one martingale `exp (t S k) / ∏ i < k, E[exp (t X i)]` at the level
`exp (t ε) / B`. -/
theorem measureReal_exists_partialSum_ge_le_exp_mul_of_prod_mgf_le (h_indep : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) {t : ℝ} (hexp : ∀ i, Integrable (fun ω ↦ exp (t * X i ω)) μ)
    (ht : 0 ≤ t) {n : ℕ} {B : ℝ} (hB : ∀ k ≤ n, ∏ i ∈ Finset.range k, mgf (X i) μ t ≤ B)
    (ε : ℝ) :
    μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω} ≤ exp (-t * ε) * B := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set Q : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.range k, mgf (X i) μ t
  have hQpos (k : ℕ) : 0 < Q k := Finset.prod_pos fun i _ ↦ mgf_pos (hexp i)
  have hB0 : 0 < B := (hQpos 0).trans_le (hB 0 n.zero_le)
  have hM := TauCeti.Probability.martingale_exp_mul_sum_div_prod_mgf
    (TauCeti.Probability.stronglyMeasurable_natural_sum hXm)
    (TauCeti.Probability.indep_comap_natural_sum hXm h_indep) hexp (r := t)
  set M : ℕ → Ω → ℝ := fun k ω ↦ exp (t * ∑ i ∈ Finset.range k, X i ω) / Q k
  have hM0 : 0 ≤ M := fun k ω ↦ div_nonneg (exp_pos _).le (hQpos k).le
  -- The martingale has mean one.
  have hmean : ∫ ω, M n ω ∂μ = 1 := by
    rw [← setIntegral_univ, ← hM.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ]
    simp [M, Q]
  set c : ℝ := exp (t * ε) / B
  have hc : 0 < c := div_pos (exp_pos _) hB0
  have hdoob := hM.submartingale.mul_measure_exists_mem_le_le hM0 c.toNNReal
    (F := Finset.range (n + 1)) (T := n) fun k hk ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Real.coe_toNNReal _ hc.le, hmean, ENNReal.ofReal_one] at hdoob
  have hdoob' : c * μ.real {ω | ∃ k ∈ Finset.range (n + 1), c ≤ M k ω} ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hdoob
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hc.le, ← measureReal_def,
      ENNReal.toReal_one] at h
  -- If `ε ≤ S k` with `k ≤ n`, then `c ≤ M k`, since `Q k ≤ B`.
  have hsub : {ω | ∃ k ≤ n, ε ≤ partialSum X k ω} ⊆
      {ω | ∃ k ∈ Finset.range (n + 1), c ≤ M k ω} := by
    rintro ω ⟨k, hk, hεk⟩
    refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), ?_⟩
    rw [partialSum_apply] at hεk
    exact div_le_div₀ (exp_pos _).le (exp_le_exp.2 (mul_le_mul_of_nonneg_left hεk ht))
      (hQpos k) (hB k hk)
  calc μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω}
      ≤ μ.real {ω | ∃ k ∈ Finset.range (n + 1), c ≤ M k ω} := measureReal_mono hsub
    _ ≤ 1 / c := (le_div_iff₀' hc).2 hdoob'
    _ = exp (-t * ε) * B := by
        simp only [c, neg_mul, exp_neg]
        field_simp

/-- **The maximal Chernoff bound for independent sums.** Let `X` be an independent family,
`n : ℕ` and `0 ≤ t`, and suppose that `1 ≤ E[exp (t X i)]` for every `i < n`, as holds by
Jensen's inequality when `0 ≤ E[X i]`. Then the probability that some partial sum
`S k = ∑ i < k, X i` with `k ≤ n` reaches `ε` is at most the Chernoff bound for `S n`:
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]`. -/
theorem measureReal_exists_partialSum_ge_le_exp_mul_mgf (h_indep : iIndepFun X μ) {n : ℕ}
    {t : ℝ} (hmgf : ∀ i < n, 1 ≤ mgf (X i) μ t) (ht : 0 ≤ t) (ε : ℝ) :
    μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω} ≤ exp (-t * ε) * mgf (partialSum X n) μ t := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht
  · simp
  -- A positive moment-generating function comes from an integrable exponential, and for `t ≠ 0`
  -- the summand is then almost everywhere measurable.
  have hexp (i : ℕ) (hi : i < n) : Integrable (fun ω ↦ exp (t * X i ω)) μ :=
    mgf_pos_iff.1 (zero_lt_one.trans_le (hmgf i hi))
  have hXm (i : ℕ) (hi : i < n) : AEMeasurable (X i) μ :=
    aemeasurable_of_aemeasurable_exp_mul ht.ne' (hexp i hi).aemeasurable
  -- Replace the summands by a measurable independent family, vanishing from `n` on.
  obtain ⟨Y, hYm, hXYi, hY0, hindY⟩ := h_indep.exists_measurable_ae_eq (s := {i | i < n}) hXm 0
  have hXY : ∀ᵐ ω ∂μ, ∀ i < n, X i ω = Y i ω := (ae_ball_iff (Set.to_countable _)).2 hXYi
  -- The new summands satisfy the hypotheses of the measurable case for every index.
  have hexpY (i : ℕ) : Integrable (fun ω ↦ exp (t * Y i ω)) μ := by
    by_cases hi : i < n
    · refine (hexp i hi).congr ?_
      filter_upwards [hXYi i hi] with ω hω using by rw [hω]
    · simp [hY0 i hi]
  -- The partial sums up to `n` agree almost surely with those of `X`.
  have hsum : ∀ᵐ ω ∂μ, ∀ k ≤ n, partialSum X k ω = partialSum Y k ω := by
    filter_upwards [hXY] with ω hω k hk
    simp only [partialSum_apply]
    exact Finset.sum_congr rfl fun i hi ↦ hω i ((Finset.mem_range.1 hi).trans_le hk)
  have hmgfY : mgf (partialSum X n) μ t = ∏ i ∈ Finset.range n, mgf (Y i) μ t := by
    rw [mgf_congr (hsum.mono fun ω hω ↦ hω n le_rfl), ← hindY.mgf_sum hYm]
    congr 1
    ext ω
    simp [partialSum_apply]
  rw [hmgfY]
  refine le_trans (le_of_eq (measureReal_congr ?_))
    (hindY.measureReal_exists_partialSum_ge_le_exp_mul_of_prod_mgf_le
      hYm hexpY ht.le (n := n) (fun k hk ↦ ?_) ε)
  · filter_upwards [hsum] with ω hω
    exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hω k hk]
  · -- The partial products of moment-generating functions increase up to time `n`.
    have hmgfY (i : ℕ) (hi : i ∈ Finset.range n) : 1 ≤ mgf (Y i) μ t := by
      rw [← mgf_congr (hXYi i (Finset.mem_range.1 hi))]
      exact hmgf i (Finset.mem_range.1 hi)
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_subset_range.2 hk)
      (fun i _ ↦ mgf_nonneg) fun i hi _ ↦ hmgfY i hi

end ProbabilityTheory.iIndepFun
