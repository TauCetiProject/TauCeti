/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Ruin.ExponentialMartingale

/-!
# Maximal forms of the Chernoff and Bernstein bounds for independent sums

Let `X 0, X 1, …` be independent real random variables and
`S k = TauCeti.Probability.partialSum X k = ∑ i < k, X i` their partial sums. For `t ≥ 0`,
the process `exp (t S k) / ∏ i < k, E[exp (t X i)]` is a mean-one martingale for the natural
filtration of the walk (`TauCeti.Probability.martingale_exp_mul_sum_div_prod_mgf`), so Doob's
maximal inequality bounds the probability that some partial sum `S k`, `k ≤ n`, reaches `ε` by
`exp (-t ε)` times any bound `B` on the partial products `∏ i < k, E[exp (t X i)]`, `k ≤ n`.
When every factor is at most `1`, as for the increments in Lundberg's inequality, one may take
`B = 1`. When every factor is at least `1`, as by Jensen's inequality for summands with
`E[X i] ≥ 0`, the products increase, and the bound is the Chernoff bound for the last partial sum
alone: `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]`.

Combined with Bernstein's bound on the moment-generating function of `S n`, this gives the
maximal form of Bernstein's inequality: if the `X i`, `i < n`, have mean `0`, finite second
moments and `X i ≤ b` almost surely, and `v = ∑ i < n, E[X i ^ 2]`, then
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, the same bound as for `S n` alone.
This is the estimate on the maxima of the partial sums along geometric blocks that drives the
upper half of Kolmogorov's law of the iterated logarithm.

Apart from the independence of the whole family, the maximal Chernoff and Bernstein bounds
constrain only the summands `X i` with `i < n`: the others need not even be measurable.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_exp_mul_of_prod_mgf_le`:
  Doob's inequality for the exponential martingale,
  `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) B` when `∏ i < k, E[exp (t X i)] ≤ B` for all `k ≤ n`;
* `ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_exp_mul_mgf`: the maximal
  Chernoff bound `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]` for `t ≥ 0` and
  `E[exp (t X i)] ≥ 1`;
* `ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_of_ae_le`: **the maximal
  Bernstein inequality** for the upper tail;
* `ProbabilityTheory.iIndepFun.measureReal_exists_abs_partialSum_ge_le_of_abs_le`: the two-sided
  form `P(∃ k ≤ n, ε ≤ |S k|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` when `|X i| ≤ b`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135, §2, pp. 132–133, where his Hilfssatz V plays the role of Doob's maximal inequality.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.8.
-/

public section

open MeasureTheory ProbabilityTheory Real
open TauCeti.Probability (partialSum partialSum_apply partialSum_neg)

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

/-- An independent family whose summands with index `< n` are almost everywhere measurable
agrees with a measurable independent family `Y` below `n`, almost surely, where `Y` vanishes
almost surely from `n` on. -/
private theorem exists_measurable_ae_eq (h_indep : iIndepFun X μ) {n : ℕ}
    (hXm : ∀ i < n, AEMeasurable (X i) μ) :
    ∃ Y : ℕ → Ω → ℝ, iIndepFun Y μ ∧ (∀ i, Measurable (Y i)) ∧
      (∀ᵐ ω ∂μ, ∀ i < n, X i ω = Y i ω) ∧ ∀ i, n ≤ i → Y i =ᵐ[μ] 0 := by
  -- Replace the summands with index `≥ n` by `0`, then every summand by a measurable version.
  set X' : ℕ → Ω → ℝ := fun i ω ↦ if i < n then X i ω else 0
  have hX'm (i : ℕ) : AEMeasurable (X' i) μ := by
    by_cases hi : i < n
    · simpa [X', hi] using hXm i hi
    · simp [X', hi]
  refine ⟨fun i ↦ (hX'm i).mk (X' i), (h_indep.comp (fun i (x : ℝ) ↦ if i < n then x else 0)
    fun i ↦ by by_cases hi : i < n <;> simp only [hi, ↓reduceIte] <;> fun_prop).congr
      fun i ↦ (hX'm i).ae_eq_mk, fun i ↦ (hX'm i).measurable_mk, ?_, fun i hi ↦
    (hX'm i).ae_eq_mk.symm.trans (.of_forall fun ω ↦ by simp [X', hi.not_gt])⟩
  filter_upwards [ae_all_iff.2 fun i ↦ (hX'm i).ae_eq_mk] with ω hω i hi
  exact (show X i ω = X' i ω by simp [X', hi]).trans (hω i)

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
  -- A nonzero moment-generating function comes from an integrable exponential, and for `t ≠ 0`
  -- the summand is then almost everywhere measurable.
  have hexp (i : ℕ) (hi : i < n) : Integrable (fun ω ↦ exp (t * X i ω)) μ := by
    by_contra h
    linarith [hmgf i hi, mgf_undef (μ := μ) (t := t) h]
  have hXm (i : ℕ) (hi : i < n) : AEMeasurable (X i) μ :=
    ((measurable_log.comp_aemeasurable (hexp i hi).aemeasurable).div_const t).congr
      (.of_forall fun ω ↦ by simp [ht.ne'])
  obtain ⟨Y, hindY, hYm, hXY, hY0⟩ := exists_measurable_ae_eq h_indep hXm
  have hXYi (i : ℕ) (hi : i < n) : X i =ᵐ[μ] Y i := by
    filter_upwards [hXY] with ω hω using hω i hi
  -- The new summands satisfy the hypotheses of the measurable case for every index.
  have hexpY (i : ℕ) : Integrable (fun ω ↦ exp (t * Y i ω)) μ := by
    by_cases hi : i < n
    · refine (hexp i hi).congr ?_
      filter_upwards [hXYi i hi] with ω hω using by rw [hω]
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [hY0 i (not_lt.1 hi)] with ω hω using by simp [hω]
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

/-- **The maximal Bernstein inequality.** Let `X` be an independent family and `n : ℕ`, and
suppose that for every `i < n` the summand `X i` has mean zero, a finite second moment and
`X i ≤ b` almost surely. Let `v = ∑ i < n, E[X i ^ 2]`. Then for `0 ≤ ε`, the probability that
some partial sum `S k = ∑ i < k, X i` with `k ≤ n` reaches `ε` obeys Bernstein's bound for `S n`:
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_exists_partialSum_ge_le_of_ae_le (h_indep : iIndepFun X μ) {n : ℕ}
    {b ε : ℝ} (hX : ∀ i < n, MemLp (X i) 2 μ) (hmean : ∀ i < n, μ[X i] = 0)
    (hb : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω} ≤
      exp (-ε ^ 2 / (2 * ((∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v := ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rcases hε.eq_or_lt with rfl | hε
  · simp
  rcases hv0.eq_or_lt with hv | hv
  · -- Zero variance: the summands vanish almost surely, so the event is null.
    have hzero : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n, X i ω = 0 :=
      (TauCeti.sum_integral_sq_eq_zero_iff fun i hi ↦
        (hX i (Finset.mem_range.1 hi)).integrable_sq).1 hv.symm
    have hnull : μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null ?_ (ae_iff.1 hzero)
      rintro ω ⟨k, hk, hεk⟩ hall
      have hS : partialSum X k ω = 0 := (partialSum_apply X k ω).trans <|
        Finset.sum_eq_zero fun i hi ↦
          hall i (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hk))
      linarith
    rw [hnull]
    positivity
  -- Positive variance: optimise the maximal Chernoff bound over `t`.
  refine TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp hv hε.le fun t ht htb ↦ ?_
  have hexp (i : ℕ) (hi : i < n) : Integrable (fun ω ↦ exp (t * X i ω)) μ :=
    integrable_exp_mul_of_le t b ht (hX i hi).aestronglyMeasurable.aemeasurable (hb i hi)
  calc μ.real {ω | ∃ k ≤ n, ε ≤ partialSum X k ω}
      ≤ exp (-t * ε) * mgf (partialSum X n) μ t :=
        h_indep.measureReal_exists_partialSum_ge_le_exp_mul_mgf (fun i hi ↦ by
          simpa [hmean i hi] using TauCeti.exp_mul_integral_le_mgf
            ((hX i hi).integrable one_le_two) (hexp i hi)) ht ε
    _ ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3))) := by
        rw [show partialSum X n = fun ω ↦ ∑ i ∈ Finset.range n, X i ω from
          funext (partialSum_apply X n)]
        gcongr
        exact h_indep.mgf_sum_le_exp_of_ae_le (fun i hi ↦ hX i (Finset.mem_range.1 hi))
          (fun i hi ↦ hmean i (Finset.mem_range.1 hi)) (fun i hi ↦ hb i (Finset.mem_range.1 hi))
          ht htb

/-- **The maximal Bernstein inequality, two-sided form.** Let `X` be an independent family and
`n : ℕ`, and suppose that for every `i < n` the summand `X i` is almost everywhere measurable with
mean zero and `|X i| ≤ b` almost surely. Let `v = ∑ i < n, E[X i ^ 2]`. Then for `0 ≤ ε`,
`P(∃ k ≤ n, ε ≤ |S k|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, where
`S k = ∑ i < k, X i`. -/
theorem measureReal_exists_abs_partialSum_ge_le_of_abs_le (h_indep : iIndepFun X μ)
    {n : ℕ} {b ε : ℝ} (hX : ∀ i < n, AEMeasurable (X i) μ) (hmean : ∀ i < n, μ[X i] = 0)
    (hb : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ |partialSum X k ω|} ≤
      2 * exp (-ε ^ 2 / (2 * ((∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i < n, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  -- The lower deviations are the upper deviations of the negated family.
  have hneg_indep : iIndepFun (-X) μ := h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hlow := hneg_indep.measureReal_exists_partialSum_ge_le_of_ae_le (n := n) (b := b)
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω) hε
  have hupper := h_indep.measureReal_exists_partialSum_ge_le_of_ae_le hL2 hmean
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω) hε
  simp only [partialSum_neg, Pi.neg_apply, neg_sq] at hlow
  calc μ.real {ω | ∃ k ≤ n, ε ≤ |partialSum X k ω|}
      ≤ μ.real ({ω | ∃ k ≤ n, ε ≤ partialSum X k ω} ∪
          {ω | ∃ k ≤ n, ε ≤ -partialSum X k ω}) := by
        refine measureReal_mono (fun ω ⟨k, hk, hεk⟩ ↦ ?_)
        rcases le_abs'.1 hεk with h | h
        · exact Or.inr ⟨k, hk, by linarith⟩
        · exact Or.inl ⟨k, hk, h⟩
    _ ≤ _ := (measureReal_union_le _ _).trans ((add_le_add hupper hlow).trans_eq (by ring))

end ProbabilityTheory.iIndepFun
