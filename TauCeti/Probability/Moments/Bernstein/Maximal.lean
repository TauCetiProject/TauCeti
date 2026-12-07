/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Bernstein.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Ruin.ExponentialMartingale

/-!
# Maximal forms of the Chernoff and Bernstein bounds for independent sums

Let `X 0, X 1, …` be independent real random variables and `S k = ∑ i < k, X i` their partial
sums. For `t ≥ 0` and summands with `E[X i] ≥ 0`, the process `exp (t S k)` is a submartingale for
the natural filtration of the walk, since it is the martingale
`exp (t S k) / ∏ i < k, E[exp (t X i)]` (`TauCeti.Probability.martingale_exp_mul_sum_div_prod_mgf`)
times the nondecreasing factor `∏ i < k, E[exp (t X i)]`, each of whose factors is at least `1` by
Jensen's inequality. Doob's maximal inequality then bounds the probability that some partial sum
`S k`, `k ≤ n`, reaches `ε` by the Chernoff bound for the last one alone:
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]`.

Combined with Bernstein's bound on the moment-generating function of `S n`, this gives the
maximal form of Bernstein's inequality: if the `X i`, `i < n`, have mean `0`, finite second
moments and `X i ≤ b` almost surely, and `v = ∑ i < n, E[X i ^ 2]`, then
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, the same bound as for `S n` alone.
This is the estimate on the maxima of the partial sums along geometric blocks that drives the
upper half of Kolmogorov's law of the iterated logarithm.

Apart from the independence of the whole family, only the summands `X i` with `i < n` are
constrained: the others need not even be measurable.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_exists_sum_ge_le_exp_mul_mgf`: the maximal Chernoff
  bound `P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]` for `t ≥ 0` and `E[X i] ≥ 0`;
* `ProbabilityTheory.iIndepFun.measureReal_exists_sum_ge_le_of_ae_le`: **the maximal Bernstein
  inequality** for the upper tail;
* `ProbabilityTheory.iIndepFun.measureReal_exists_abs_sum_ge_le_of_abs_le`: the two-sided form
  `P(∃ k ≤ n, ε ≤ |S k|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` when `|X i| ≤ b`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135, §2, pp. 132–133, where his Hilfssatz V plays the role of Doob's maximal inequality.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.8.
-/

public section

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace ProbabilityTheory.iIndepFun

variable {X : ℕ → Ω → ℝ}

/-- The maximal Chernoff bound for a measurable independent family whose moment-generating
functions at `t ≥ 0` are all at least `1`: Doob's maximal inequality for the nonnegative martingale
`M k = exp (t S k) / ∏ i < k, E[exp (t X i)]` at the level `exp (t ε) / ∏ i < n, E[exp (t X i)]`,
which every `M k` with `k ≤ n` and `ε ≤ S k` reaches. -/
private theorem measureReal_exists_sum_ge_le_exp_mul_mgf_of_measurable (h_indep : iIndepFun X μ)
    (hXm : ∀ i, Measurable (X i)) {t : ℝ} (hexp : ∀ i, Integrable (fun ω ↦ exp (t * X i ω)) μ)
    (hmgf : ∀ i, 1 ≤ mgf (X i) μ t) (ht : 0 ≤ t) (n : ℕ) (ε : ℝ) :
    μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ t := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set Q : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.range k, mgf (X i) μ t
  have hQpos (k : ℕ) : 0 < Q k := Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (hmgf i)
  have hM := TauCeti.Probability.martingale_exp_mul_sum_div_prod_mgf
    (TauCeti.Probability.stronglyMeasurable_natural_sum hXm)
    (TauCeti.Probability.indep_comap_natural_sum hXm h_indep) hexp (r := t)
  set M : ℕ → Ω → ℝ := fun k ω ↦ exp (t * ∑ i ∈ Finset.range k, X i ω) / Q k
  have hM0 : 0 ≤ M := fun k ω ↦ div_nonneg (exp_pos _).le (hQpos k).le
  set c : ℝ := exp (t * ε) / Q n
  have hc : 0 < c := div_pos (exp_pos _) (hQpos n)
  have hdoob := hM.submartingale.mul_measure_exists_mem_le_le hM0 c.toNNReal
    (F := Finset.range (n + 1)) (T := n) fun k hk ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Real.coe_toNNReal _ hc.le] at hdoob
  have hdoob' : c * μ.real {ω | ∃ k ∈ Finset.range (n + 1), c ≤ M k ω} ≤
      mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ t / Q n := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hc.le, ← measureReal_def,
      ENNReal.toReal_ofReal (integral_nonneg (hM0 n)), integral_div] at h
  -- If `ε ≤ S k` with `k ≤ n`, then `c ≤ M k`, since `Q k ≤ Q n`.
  have hsub : {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ⊆
      {ω | ∃ k ∈ Finset.range (n + 1), c ≤ M k ω} := by
    rintro ω ⟨k, hk, hεk⟩
    refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), ?_⟩
    exact div_le_div₀ (exp_pos _).le (exp_le_exp.2 (mul_le_mul_of_nonneg_left hεk ht))
      (hQpos k) (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_subset_range.2 hk)
        (fun i _ ↦ zero_le_one.trans (hmgf i)) fun i _ _ ↦ hmgf i)
  calc μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω}
      ≤ μ.real {ω | ∃ k ∈ Finset.range (n + 1), c ≤ M k ω} := measureReal_mono hsub
    _ ≤ mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ t / Q n / c := (le_div_iff₀' hc).2 hdoob'
    _ = exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ t := by
        simp only [c, neg_mul, exp_neg]
        field_simp [(hQpos n).ne']

/-- **The maximal Chernoff bound for independent sums.** Let `X` be an independent family and
`n : ℕ`, and suppose that for every `i < n` the summand `X i` is integrable with `0 ≤ E[X i]` and
`exp (t X i)` is integrable, where `0 ≤ t`. Then the probability that some partial sum
`S k = ∑ i < k, X i` with `k ≤ n` reaches `ε` is at most the Chernoff bound for `S n`:
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-t ε) E[exp (t S n)]`. -/
theorem measureReal_exists_sum_ge_le_exp_mul_mgf (h_indep : iIndepFun X μ) {n : ℕ} {t : ℝ}
    (hint : ∀ i < n, Integrable (X i) μ) (hmean : ∀ i < n, 0 ≤ μ[X i])
    (hexp : ∀ i < n, Integrable (fun ω ↦ exp (t * X i ω)) μ) (ht : 0 ≤ t) (ε : ℝ) :
    μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ t := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  -- Replace the summands with index `≥ n` by `0`, then every summand by a measurable version.
  set X' : ℕ → Ω → ℝ := fun i ω ↦ if i < n then X i ω else 0
  have hX'm (i : ℕ) : AEMeasurable (X' i) μ := by
    by_cases hi : i < n
    · simpa [X', hi] using (hint i hi).aemeasurable
    · simp [X', hi]
  set Y : ℕ → Ω → ℝ := fun i ↦ (hX'm i).mk (X' i)
  have hindY : iIndepFun Y μ :=
    (h_indep.comp (fun i (x : ℝ) ↦ if i < n then x else 0) fun i ↦ by
      by_cases hi : i < n <;> simp only [hi, ↓reduceIte] <;> fun_prop).congr
      fun i ↦ (hX'm i).ae_eq_mk
  have hXY : ∀ᵐ ω ∂μ, ∀ i < n, X i ω = Y i ω := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hX'm i).ae_eq_mk] with ω hω i hi
    exact (show X i ω = X' i ω by simp [X', hi]).trans (hω i)
  have hY0 : ∀ i, n ≤ i → Y i =ᵐ[μ] 0 := fun i hi ↦
    (hX'm i).ae_eq_mk.symm.trans (.of_forall fun ω ↦ by simp [X', hi.not_gt])
  -- The new summands satisfy the hypotheses of the measurable case for every index.
  have hexpY (i : ℕ) : Integrable (fun ω ↦ exp (t * Y i ω)) μ := by
    by_cases hi : i < n
    · refine (hexp i hi).congr ?_
      filter_upwards [hXY] with ω hω using by rw [hω i hi]
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [hY0 i (not_lt.1 hi)] with ω hω using by simp [hω]
  have hmgf (i : ℕ) : 1 ≤ mgf (Y i) μ t := by
    by_cases hi : i < n
    · rw [← mgf_congr (show X i =ᵐ[μ] Y i by filter_upwards [hXY] with ω hω using hω i hi)]
      calc (1 : ℝ) ≤ exp (t * ∫ ω, X i ω ∂μ) := one_le_exp (mul_nonneg ht (hmean i hi))
        _ ≤ mgf (X i) μ t := TauCeti.exp_mul_integral_le_mgf (hint i hi) (hexp i hi)
    · rw [mgf_congr (hY0 i (not_lt.1 hi))]
      simp [mgf]
  -- The partial sums up to `n` agree almost surely with those of `X`.
  have hsum : ∀ᵐ ω ∂μ, ∀ k ≤ n, ∑ i ∈ Finset.range k, X i ω = ∑ i ∈ Finset.range k, Y i ω := by
    filter_upwards [hXY] with ω hω k hk using
      Finset.sum_congr rfl fun i hi ↦ hω i ((Finset.mem_range.1 hi).trans_le hk)
  rw [mgf_congr (hsum.mono fun ω hω ↦ hω n le_rfl)]
  refine le_trans (le_of_eq (measureReal_congr ?_))
    (measureReal_exists_sum_ge_le_exp_mul_mgf_of_measurable hindY
      (fun i ↦ (hX'm i).measurable_mk) hexpY hmgf ht n ε)
  filter_upwards [hsum] with ω hω
  exact exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hω k hk]

/-- **The maximal Bernstein inequality.** Let `X` be an independent family and `n : ℕ`, and
suppose that for every `i < n` the summand `X i` has mean zero, a finite second moment and
`X i ≤ b` almost surely. Let `v = ∑ i < n, E[X i ^ 2]`. Then for `0 ≤ ε`, the probability that
some partial sum `S k = ∑ i < k, X i` with `k ≤ n` reaches `ε` obeys Bernstein's bound for `S n`:
`P(∃ k ≤ n, ε ≤ S k) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_exists_sum_ge_le_of_ae_le (h_indep : iIndepFun X μ) {n : ℕ} {b ε : ℝ}
    (hX : ∀ i < n, MemLp (X i) 2 μ) (hmean : ∀ i < n, μ[X i] = 0)
    (hb : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ≤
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
    have hnull : μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null ?_ (ae_iff.1 hzero)
      rintro ω ⟨k, hk, hεk⟩ hall
      have hS : ∑ i ∈ Finset.range k, X i ω = 0 := Finset.sum_eq_zero fun i hi ↦
        hall i (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hk))
      linarith
    rw [hnull]
    positivity
  -- Positive variance: optimise the maximal Chernoff bound over `t`.
  refine TauCeti.le_exp_neg_sq_div_of_forall_le_exp_mul_exp hv hε.le fun t ht htb ↦ ?_
  calc μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω}
      ≤ exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) μ t :=
        h_indep.measureReal_exists_sum_ge_le_exp_mul_mgf
          (fun i hi ↦ (hX i hi).integrable one_le_two) (fun i hi ↦ (hmean i hi).ge)
          (fun i hi ↦ integrable_exp_mul_of_le t b ht
            (hX i hi).aestronglyMeasurable.aemeasurable (hb i hi)) ht ε
    _ ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3))) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_of_ae_le (fun i hi ↦ hX i (Finset.mem_range.1 hi))
          (fun i hi ↦ hmean i (Finset.mem_range.1 hi)) (fun i hi ↦ hb i (Finset.mem_range.1 hi))
          ht htb

/-- **The maximal Bernstein inequality, two-sided form.** Let `X` be an independent family and
`n : ℕ`, and suppose that for every `i < n` the summand `X i` is almost everywhere measurable with
mean zero and `|X i| ≤ b` almost surely. Let `v = ∑ i < n, E[X i ^ 2]`. Then for `0 ≤ ε`,
`P(∃ k ≤ n, ε ≤ |S k|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, where
`S k = ∑ i < k, X i`. -/
theorem measureReal_exists_abs_sum_ge_le_of_abs_le (h_indep : iIndepFun X μ)
    {n : ℕ} {b ε : ℝ} (hX : ∀ i < n, AEMeasurable (X i) μ) (hmean : ∀ i < n, μ[X i] = 0)
    (hb : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ |∑ i ∈ Finset.range k, X i ω|} ≤
      2 * exp (-ε ^ 2 / (2 * ((∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i < n, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  -- The lower deviations are the upper deviations of the negated family.
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hlow := hneg_indep.measureReal_exists_sum_ge_le_of_ae_le (n := n) (b := b)
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω) hε
  have hupper := h_indep.measureReal_exists_sum_ge_le_of_ae_le hL2 hmean
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω) hε
  simp only [neg_sq, Finset.sum_neg_distrib] at hlow
  calc μ.real {ω | ∃ k ≤ n, ε ≤ |∑ i ∈ Finset.range k, X i ω|}
      ≤ μ.real ({ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ∪
          {ω | ∃ k ≤ n, ε ≤ -∑ i ∈ Finset.range k, X i ω}) := by
        refine measureReal_mono (fun ω ⟨k, hk, hεk⟩ ↦ ?_)
        rcases le_abs'.1 hεk with h | h
        · exact Or.inr ⟨k, hk, by linarith⟩
        · exact Or.inl ⟨k, hk, h⟩
    _ ≤ _ := (measureReal_union_le _ _).trans ((add_le_add hupper hlow).trans_eq (by ring))

end ProbabilityTheory.iIndepFun
