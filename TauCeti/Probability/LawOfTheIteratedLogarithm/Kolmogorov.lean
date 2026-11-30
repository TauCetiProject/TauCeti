/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LawOfTheIteratedLogarithm.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.KolmogorovExponential

/-!
# Kolmogorov's and Khinchin's laws of the iterated logarithm

This file establishes Kolmogorov's and Khinchin's laws of the iterated logarithm for partial sums
of independent real random variables:

* `ProbabilityTheory.iIndepFun.kolmogorov_lil`: **Kolmogorov's law of the iterated logarithm**
  for independent, centred, bounded random variables `X n` satisfying `|X n| ≤ m n` almost
  surely, `B n = ∑ i < n, E[X i ^ 2] → ∞`, and
  `m n / √(B (n + 1) / log log B (n + 1)) → 0`: almost surely,
  `limsup_n (S n / √(2 B n log log B n)) = 1` and `liminf_n (S n / √(2 B n log log B n)) = -1`.
* `ProbabilityTheory.iIndepFun.khinchin_lil`: **Khinchin's law of the iterated logarithm** for
  independent Rademacher random variables (`TauCeti.Probability.rademacherMeasure`):
  almost surely, `limsup_n (S n / √(2 n log log n)) = 1` and
  `liminf_n (S n / √(2 n log log n)) = -1`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Math. Ann. 101 (1929), 126–135.
* A. Khinchin, *Über einen Satz der Wahrscheinlichkeitsrechnung*, Fundam. Math. 6 (1924), 9–20.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma memLp_two_of_ae_abs_le [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEMeasurable f μ) {M : ℝ} (hM : ∀ᵐ ω ∂μ, |f ω| ≤ M) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable M (by
    filter_upwards [hM] with ω hω
    simpa [Real.norm_eq_abs] using hω)

private lemma sq_div_next_tendsto_zero_and_ratio [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}
    (hmeas : ∀ n, AEMeasurable (X n) μ)
    (hm : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ m n)
    (hB : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = B n)
    (hBtop : Tendsto B atTop atTop)
    (hm_lim : Tendsto (fun n ↦ m n / √(B (n + 1) / log (log (B (n + 1))))) atTop (𝓝 0)) :
    (∀ n, 0 ≤ m n) ∧ B 0 = 0 ∧ Monotone B ∧
      Tendsto (fun n ↦ m n ^ 2 / B (n + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ B n / B (n + 1)) atTop (𝓝 1) := by
  have hm0 : ∀ n, 0 ≤ m n := fun n ↦ by
    obtain ⟨ω, hω⟩ := (hm n).exists
    exact (abs_nonneg _).trans hω
  have hB0 : B 0 = 0 := by simpa using (hB 0).symm
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n ↦ by
    rw [← hB n, ← hB (n + 1), Finset.sum_range_succ]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB1_top : Tendsto (fun n ↦ B (n + 1)) atTop atTop :=
    hBtop.comp (tendsto_add_atTop_nat 1)
  have hll_top : Tendsto (fun n ↦ log (log (B (n + 1)))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp hB1_top
  have hmsq_tendsto : Tendsto (fun n ↦ m n ^ 2 / B (n + 1)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n ↦ (m n / √(B (n + 1) / log (log (B (n + 1))))) ^ 2 *
        (log (log (B (n + 1))))⁻¹) atTop (𝓝 (0 ^ 2 * 0)) :=
      (hm_lim.pow 2).mul (tendsto_inv_atTop_zero.comp hll_top)
    rw [zero_pow two_ne_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hB1_top.eventually_gt_atTop (exp (exp 1))] with n hn
    have hn0 : 0 < B (n + 1) := (exp_pos _).trans hn
    have hlog : exp 1 < log (B (n + 1)) := by simpa using log_lt_log (exp_pos _) hn
    have hll : 1 < log (log (B (n + 1))) := by simpa using log_lt_log (exp_pos 1) hlog
    have hll0 : 0 < log (log (B (n + 1))) := zero_lt_one.trans hll
    have hdiv0 : 0 ≤ B (n + 1) / log (log (B (n + 1))) := by positivity
    rw [div_pow, sq_sqrt hdiv0]
    field_simp [hll0.ne', hn0.ne']
  have hBratio : Tendsto (fun n ↦ B n / B (n + 1)) atTop (𝓝 1) := by
    have hlower : Tendsto (fun n ↦ 1 - m n ^ 2 / B (n + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hmsq_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [hB1_top.eventually_gt_atTop 0] with n hn0
      have hint_le : ∫ ω, X n ω ^ 2 ∂μ ≤ m n ^ 2 := by
        have hint_sq := (memLp_two_of_ae_abs_le (hmeas n) (hm n)).integrable_sq
        have hle := integral_mono_ae hint_sq (integrable_const (m n ^ 2)) (by
          filter_upwards [hm n] with ω hω
          simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (X n ω), hm0 n, hω]) hω)
        simpa using hle
      have hdiff : B (n + 1) - B n ≤ m n ^ 2 := by
        rw [← hB (n + 1), ← hB n, Finset.sum_range_succ_sub_sum]
        exact hint_le
      rw [sub_le_iff_le_add, ← add_div, one_le_div hn0]
      linarith
    · filter_upwards [hB1_top.eventually_gt_atTop 0] with n hn0
      exact (div_le_one hn0).2 (hBmono (Nat.le_succ n))
  exact ⟨hm0, hB0, hBmono, hmsq_tendsto, hBratio⟩

private lemma geom_subseq_spec {B : ℕ → ℝ} (hBmono : Monotone B)
    (hBtop : Tendsto B atTop atTop)
    (hBratio : Tendsto (fun n ↦ B n / B (n + 1)) atTop (𝓝 1))
    {q : ℝ} (hq : 1 < q) :
    ∃ n : ℕ → ℕ, Monotone n ∧ Tendsto n atTop atTop ∧ (∀ k, q ^ k ≤ B (n k)) ∧
      Tendsto (fun k ↦ B (n k) / q ^ k) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ B (n (k + 1)) / B (n k)) atTop (𝓝 q) := by
  classical
  have hex : ∀ k : ℕ, ∃ m, q ^ k ≤ B m :=
    fun k ↦ (hBtop.eventually_ge_atTop (q ^ k)).exists
  let n : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn_spec : ∀ k, q ^ k ≤ B (n k) := fun k ↦ Nat.find_spec (hex k)
  have hn_mono : Monotone n := monotone_nat_of_le_succ fun k ↦
    Nat.find_min' (hex k) ((pow_le_pow_right₀ hq.le (Nat.le_succ k)).trans (hn_spec (k + 1)))
  have hpow_top : Tendsto (fun k : ℕ ↦ q ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hn_top : Tendsto n atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨K, hK⟩ := (hpow_top.eventually_gt_atTop (B N)).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra! hlt
    have hle : B (n k) ≤ B N := hBmono hlt.le
    linarith [hK k hk, hn_spec k]
  have hpred : Tendsto (fun k ↦ n k - 1) atTop atTop := by
    rw [tendsto_atTop_atTop] at hn_top ⊢
    intro N
    obtain ⟨K, hK⟩ := hn_top (N + 1)
    exact ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK k hk)⟩
  have hratio_prev : Tendsto (fun k ↦ B (n k) / B (n k - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m ↦ (B m / B (m + 1))⁻¹) atTop (𝓝 1) := by
      simpa using hBratio.inv₀ one_ne_zero
    refine (hinv.comp hpred).congr' ?_
    filter_upwards [hn_top.eventually_ge_atTop 1] with k hk
    have hnk : n k - 1 + 1 = n k := Nat.sub_add_cancel hk
    simp [hnk, inv_div]
  have hdiv : Tendsto (fun k ↦ B (n k) / q ^ k) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_prev ?_ ?_
    · filter_upwards with k
      exact (one_le_div (pow_pos hq0 k)).2 (hn_spec k)
    · filter_upwards [hn_top.eventually_ge_atTop 1,
        (hBtop.comp hpred).eventually_gt_atTop 0] with k hk1 hpos
      dsimp only [Function.comp_def] at hpos
      have hk0 : n k - 1 < n k := Nat.sub_lt hk1 zero_lt_one
      have hlt : B (n k - 1) < q ^ k := lt_of_not_ge (Nat.find_min (hex k) hk0)
      exact div_le_div_of_nonneg_left ((pow_pos hq0 k).le.trans (hn_spec k)) hpos hlt.le
  have hstep : Tendsto (fun k ↦ B (n (k + 1)) / B (n k)) atTop (𝓝 q) := by
    have h1 : Tendsto (fun k ↦ B (n (k + 1)) / q ^ (k + 1) * q / (B (n k) / q ^ k)) atTop
        (𝓝 (1 * q / 1)) :=
      ((hdiv.comp (tendsto_add_atTop_nat 1)).mul_const q).div hdiv one_ne_zero
    simp only [one_mul, div_one] at h1
    refine h1.congr' ?_
    filter_upwards with k
    have hqpow : q ^ (k + 1) = q ^ k * q := pow_succ q k
    have hBk : 0 < B (n k) := (pow_pos hq0 k).trans_le (hn_spec k)
    rw [hqpow]
    field_simp [(pow_pos hq0 k).ne', hq0.ne', hBk.ne']
  exact ⟨n, hn_mono, hn_top, hn_spec, hdiv, hstep⟩

private lemma tendsto_log_log_div_log_of_div_rpow {f : ℕ → ℝ} {r c : ℝ}
    (hr : 1 < r) (hc : 0 < c) (hf : Tendsto (fun k ↦ f k / r ^ k) atTop (𝓝 c)) :
    Tendsto (fun k ↦ log (log (f k)) / log (k : ℝ)) atTop (𝓝 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < log r := log_pos hr
  have hlogf_div : Tendsto (fun k ↦ log (f k) / (k * log r)) atTop (𝓝 1) := by
    have hlogc : Tendsto (fun k ↦ log (f k / r ^ k)) atTop (𝓝 (log c)) :=
      (continuousAt_log hc.ne').tendsto.comp hf
    have hdiv0 : Tendsto (fun k : ℕ ↦ log (f k / r ^ k) / (k * log r)) atTop (𝓝 0) :=
      hlogc.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hlogr)
    have h1 : Tendsto (fun k : ℕ ↦ log (f k / r ^ k) / (k * log r) + 1) atTop (𝓝 (0 + 1)) :=
      hdiv0.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hf.eventually (Ioi_mem_nhds (half_lt_self hc)),
      eventually_ge_atTop 1] with k hfk hk1
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hfk_pos : 0 < f k := (div_pos_iff_of_pos_right (pow_pos hr0 k)).1
      (lt_trans (by positivity) hfk)
    rw [log_div hfk_pos.ne' (pow_pos hr0 k).ne', log_pow]
    field_simp [hk0.ne', hlogr.ne']
    ring
  have hlog_k_top : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_err : Tendsto (fun k ↦ log (log (f k) / (k * log r)) / log (k : ℝ))
      atTop (𝓝 0) := by
    have hlog1 : Tendsto (fun k ↦ log (log (f k) / (k * log r))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, log_one] using
        (continuousAt_log one_ne_zero).tendsto.comp hlogf_div
    exact hlog1.div_atTop hlog_k_top
  have hlogr_err : Tendsto (fun k : ℕ ↦ log (log r) / log (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_k_top
  have hsum : Tendsto (fun k ↦ log (log (f k) / (k * log r)) / log (k : ℝ) + 1 +
      log (log r) / log (k : ℝ)) atTop (𝓝 (0 + 1 + 0)) :=
    (hlog_err.add tendsto_const_nhds).add hlogr_err
  simp only [zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hlogf_div.eventually (Ioi_mem_nhds zero_lt_one),
    eventually_ge_atTop 2] with k hratio hk2
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans hk_gt1
  have hlogk_pos : 0 < log (k : ℝ) := log_pos hk_gt1
  have hlogf_pos : 0 < log (f k) := (div_pos_iff_of_pos_right (by positivity)).1 hratio
  rw [log_div hlogf_pos.ne' (by positivity), log_mul hk0.ne' hlogr.ne']
  field_simp [hlogk_pos.ne']
  ring

private def maxBound (m : ℕ → ℝ) (N : ℕ) : ℝ :=
  if h : 0 < N then (Finset.range N).sup' (Finset.nonempty_range_iff.mpr h.ne') m else 0

private lemma le_maxBound {m : ℕ → ℝ} {i N : ℕ} (hi : i < N) : m i ≤ maxBound m N := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  simp only [maxBound, hN, ↓reduceDIte]
  exact Finset.le_sup' m (Finset.mem_range.mpr hi)

private lemma maxBound_nonneg {m : ℕ → ℝ} (hm0 : ∀ i, 0 ≤ m i) (N : ℕ) :
    0 ≤ maxBound m N := by
  by_cases hN : 0 < N
  · exact (hm0 0).trans (le_maxBound hN)
  · simp [maxBound, hN]

private lemma maxBound_div_sqrt_tendsto_zero {m B : ℕ → ℝ} {K : ℕ → ℕ}
    (hm0 : ∀ i, 0 ≤ m i) (hBmono : Monotone B) (hBtop : Tendsto B atTop atTop)
    (hm_lim : Tendsto (fun i ↦ m i / √(B (i + 1) / log (log (B (i + 1))))) atTop (𝓝 0))
    (hK_top : Tendsto K atTop atTop) :
    Tendsto (fun k ↦ maxBound m (K k) / √(B (K k) / log (log (B (K k))))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨I₀, hI₀⟩ := (Filter.eventually_atTop.1
    ((hBtop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop (exp (exp 1)) |>.and
      (Filter.eventually_atTop.2 (Metric.tendsto_atTop.1 hm_lim ε hε))))
  set M₀ : ℝ := maxBound m I₀
  have hBK_top : Tendsto (fun k ↦ B (K k)) atTop atTop := hBtop.comp hK_top
  have hφ_top : Tendsto (fun k ↦ √(B (K k) / log (log (B (K k))))) atTop atTop :=
    tendsto_sqrt_atTop.comp (TauCeti.tendsto_div_log_log_atTop.comp hBK_top)
  obtain ⟨k₀, hk₀⟩ := (Filter.eventually_atTop.1
    (hBK_top.eventually_gt_atTop (exp (exp 1)) |>.and
      (hφ_top.eventually_gt_atTop (M₀ / ε) |>.and (hK_top.eventually_gt_atTop 0))))
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨hBK_gt, hφ_gt, hK_pos⟩ := hk₀ k hk
  set φK : ℝ := √(B (K k) / log (log (B (K k))))
  have hlogK : exp 1 < log (B (K k)) := by simpa using log_lt_log (exp_pos _) hBK_gt
  have hllK : 1 < log (log (B (K k))) := by simpa using log_lt_log (exp_pos 1) hlogK
  have hBK_pos : 0 < B (K k) := (exp_pos _).trans hBK_gt
  have hφK_pos : 0 < φK := sqrt_pos.mpr (div_pos hBK_pos (zero_lt_one.trans hllK))
  have hM₀_lt : M₀ < ε * φK := by
    rw [div_lt_iff₀ hε, mul_comm] at hφ_gt
    exact hφ_gt
  have hbound : ∀ i < K k, m i < ε * φK := fun i hi ↦ by
    by_cases hiI : i < I₀
    · exact (le_maxBound hiI).trans_lt hM₀_lt
    · have hiI' : I₀ ≤ i := Nat.le_of_not_lt hiI
      obtain ⟨hBi_ge, hmi_lt⟩ := hI₀ i hiI'
      have hBi1_le : B (i + 1) ≤ B (K k) := hBmono hi
      have hdiv_le : B (i + 1) / log (log (B (i + 1))) ≤ B (K k) / log (log (B (K k))) :=
        TauCeti.div_log_log_le_div_log_log hBi_ge hBi1_le
      have hφi_le : √(B (i + 1) / log (log (B (i + 1)))) ≤ φK := sqrt_le_sqrt hdiv_le
      have hBi_log : exp 1 ≤ log (B (i + 1)) := by simpa using log_le_log (exp_pos _) hBi_ge
      have hBi_ll : 1 ≤ log (log (B (i + 1))) := by simpa using log_le_log (exp_pos 1) hBi_log
      have hBi_pos : 0 < B (i + 1) := (exp_pos _).trans_le hBi_ge
      have hφi_pos : 0 < √(B (i + 1) / log (log (B (i + 1)))) :=
        sqrt_pos.mpr (div_pos hBi_pos (zero_lt_one.trans_le hBi_ll))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hm0 i) hφi_pos.le)] at hmi_lt
      have hmi : m i < ε * √(B (i + 1) / log (log (B (i + 1)))) :=
        (div_lt_iff₀ hφi_pos).1 hmi_lt
      exact hmi.trans_le (mul_le_mul_of_nonneg_left hφi_le hε.le)
  have hmax_lt : maxBound m (K k) < ε * φK := by
    simp only [maxBound, hK_pos, ↓reduceDIte]
    exact (Finset.sup'_lt_iff _).2 fun i hi ↦ hbound i (Finset.mem_range.mp hi)
  have hmax_nn : 0 ≤ maxBound m (K k) := maxBound_nonneg hm0 (K k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hmax_nn hφK_pos.le),
    div_lt_iff₀ hφK_pos]
  exact hmax_lt

private lemma kolmogorov_lil_limsup_le_one {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ n, Measurable (X n))
    (hmean : ∀ n, μ[X n] = 0)
    (hm : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ m n)
    (hB : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = B n)
    (hBtop : Tendsto B atTop atTop)
    (hm_lim : Tendsto (fun n ↦ m n / √(B (n + 1) / log (log (B (n + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
      TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop ≤ 1 := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  obtain ⟨hm0, _, hBmono, _, hBratio⟩ :=
    sq_div_next_tendsto_zero_and_ratio (fun n ↦ (hmeas n).aemeasurable) hm hB hBtop hm_lim
  have hX_memLp : ∀ n, MemLp (X n) 2 μ := fun n ↦
    memLp_two_of_ae_abs_le (hmeas n).aemeasurable (hm n)
  suffices hδ : ∀ δ : ℝ, 0 < δ →
      ∀ᵐ ω ∂μ, limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop ≤ ((1 + δ : ℝ) : EReal) by
    have hall : ∀ᵐ ω ∂μ, ∀ r : ℕ,
        limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
          TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop ≤
            ((1 + (1 : ℝ) / (r + 1) : ℝ) : EReal) :=
      ae_all_iff.2 fun r ↦ hδ (1 / (r + 1)) (by positivity)
    filter_upwards [hall] with ω hω
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · exact le_top
    · obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 1 < z ∧ (z : EReal) = y := by
        lift y to ℝ using ⟨hy_top, (bot_le.trans_lt hy).ne'⟩
        exact ⟨y, by exact_mod_cast hy, rfl⟩
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
      have hle : ((1 + (1 : ℝ) / (r + 1) : ℝ) : EReal) ≤ (z : EReal) := by
        exact_mod_cast (by linarith : 1 + (1 : ℝ) / (r + 1) ≤ z)
      exact (hω r).trans hle
  intro δ hδ
  set q : ℝ := 1 + δ / 2
  have hq : 1 < q := by dsimp [q]; linarith
  obtain ⟨n, hn_mono, hn_top, _, hn_div, hn_step⟩ :=
    geom_subseq_spec hBmono hBtop hBratio hq
  have hn1_top : Tendsto (fun k ↦ n (k + 1)) atTop atTop :=
    hn_top.comp (tendsto_add_atTop_nat 1)
  let t : ℕ → ℝ := fun k ↦ (1 + δ) * TauCeti.iteratedLogScale (B (n k))
  let M : ℕ → ℝ := fun k ↦ maxBound m (n (k + 1))
  let E : ℕ → Set Ω := fun k ↦
    {ω | ∃ j ≤ n (k + 1), t k ≤ ∑ i ∈ Finset.range j, X i ω}
  have hM_lim : Tendsto (fun k ↦ M k / √(B (n (k + 1)) / log (log (B (n (k + 1))))))
      atTop (𝓝 0) :=
    maxBound_div_sqrt_tendsto_zero hm0 hBmono hBtop hm_lim hn1_top
  have hll_k : Tendsto (fun k ↦ log (log (B (n k))) / log (k : ℝ)) atTop (𝓝 1) :=
    tendsto_log_log_div_log_of_div_rpow hq zero_lt_one hn_div
  have hrat_uv : Tendsto (fun k ↦ B (n k) / B (n (k + 1))) atTop (𝓝 q⁻¹) := by
    simpa using hn_step.inv₀ (zero_lt_one.trans hq).ne'
  have hMt_v : Tendsto (fun k ↦ M k * t k / B (n (k + 1))) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ (1 + δ) * √2 *
        (M k / √(B (n (k + 1)) / log (log (B (n (k + 1))))))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hM_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [(hBtop.comp hn1_top).eventually_gt_atTop 0] with k hk
      have ht0 : 0 ≤ t k := mul_nonneg (by linarith) (TauCeti.iteratedLogScale_nonneg _)
      exact div_nonneg (mul_nonneg (maxBound_nonneg hm0 _) ht0) hk.le
    · filter_upwards [(hBtop.comp hn_top).eventually_ge_atTop (exp (exp 1))] with k hk
      have hle_B : B (n k) ≤ B (n (k + 1)) := hBmono (hn_mono (Nat.le_succ k))
      have hge1 : exp 1 ≤ exp (exp 1) := exp_le_exp.mpr (one_le_exp zero_le_one)
      have htk_le : t k ≤ (1 + δ) * TauCeti.iteratedLogScale (B (n (k + 1))) :=
        mul_le_mul_of_nonneg_left
          (TauCeti.iteratedLogScale_le_iteratedLogScale (hge1.trans hk) hle_B) (by linarith)
      have hk1 : exp (exp 1) ≤ B (n (k + 1)) := hk.trans hle_B
      have hB1_pos : 0 < B (n (k + 1)) := (exp_pos _).trans_le hk1
      have hlog1 : exp 1 ≤ log (B (n (k + 1))) := by simpa using log_le_log (exp_pos _) hk1
      have hll1 : 1 ≤ log (log (B (n (k + 1)))) := by simpa using log_le_log (exp_pos 1) hlog1
      have hll1_pos : 0 < log (log (B (n (k + 1)))) := zero_lt_one.trans_le hll1
      have htB : t k / B (n (k + 1)) ≤
          (1 + δ) * √2 / √(B (n (k + 1)) / log (log (B (n (k + 1))))) := by
        rw [div_le_div_iff₀ hB1_pos (sqrt_pos.mpr (div_pos hB1_pos hll1_pos))]
        refine (mul_le_mul_of_nonneg_right htk_le (by positivity)).trans_eq ?_
        rw [TauCeti.iteratedLogScale_def, mul_assoc, ← sqrt_mul (by positivity)]
        have heq : 2 * B (n (k + 1)) * log (log (B (n (k + 1)))) *
            (B (n (k + 1)) / log (log (B (n (k + 1))))) =
            2 * B (n (k + 1)) ^ 2 := by
          field_simp [hll1_pos.ne']
        rw [heq, sqrt_mul (by positivity), sqrt_sq hB1_pos.le]
        ring
      calc M k * t k / B (n (k + 1))
          = M k * (t k / B (n (k + 1))) := by ring
        _ ≤ M k * ((1 + δ) * √2 / √(B (n (k + 1)) / log (log (B (n (k + 1)))))) :=
            mul_le_mul_of_nonneg_left htB (maxBound_nonneg hm0 _)
        _ = (1 + δ) * √2 * (M k / √(B (n (k + 1)) / log (log (B (n (k + 1)))))) := by ring
  have hcoeff_lim : Tendsto (fun k ↦
      (1 + δ) ^ 2 * (B (n k) / B (n (k + 1))) / (1 + M k * t k / (3 * B (n (k + 1)))) *
        (log (log (B (n k))) / log (k : ℝ))) atTop (𝓝 ((1 + δ) ^ 2 / q)) := by
    have hden : Tendsto (fun k ↦ 1 + M k * t k / (3 * B (n (k + 1)))) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hMt_v.const_mul (1 / 3 : ℝ)
    rw [add_zero] at hden
    have hlim := ((hrat_uv.const_mul ((1 + δ) ^ 2)).div hden one_ne_zero).mul hll_k
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hlim
  have hlimit_gt : 1 + δ / 4 < (1 + δ) ^ 2 / q := by
    rw [lt_div_iff₀ (zero_lt_one.trans hq)]
    have hdiff : (1 + δ) ^ 2 - (1 + δ / 4) * q = 5 / 4 * δ + 7 / 8 * δ ^ 2 := by
      simp only [q]; ring
    linarith [sq_nonneg δ]
  have hprob_bound : ∀ᶠ k : ℕ in atTop,
      μ.real (E k) ≤ (k : ℝ) ^ (-(1 + δ / 4)) := by
    filter_upwards [(hBtop.comp hn_top).eventually_ge_atTop (exp 1),
      (hBtop.comp hn1_top).eventually_gt_atTop 0,
      hcoeff_lim.eventually (Ioi_mem_nhds hlimit_gt),
      eventually_ge_atTop 2] with k hk_exp hk1_pos hc_gt hk2
    dsimp only [Function.comp_def] at hk_exp hk1_pos
    have hbern := hindep.measureReal_exists_le_sum_ge_le_exp_of_ae_le
      (N := n (k + 1)) (b := M k) (t := t k)
      (fun i _ ↦ hX_memLp i) (fun i _ ↦ hmean i)
      (fun i hi ↦ by
        filter_upwards [hm i] with ω hω
        exact (le_abs_self (X i ω)).trans (hω.trans (le_maxBound hi)))
      (mul_nonneg (by linarith) (TauCeti.iteratedLogScale_nonneg _))
    rw [hB (n (k + 1))] at hbern
    have htk_sq : t k ^ 2 = (1 + δ) ^ 2 * (2 * B (n k) * log (log (B (n k)))) := by
      dsimp only [t]
      rw [mul_pow, TauCeti.sq_iteratedLogScale hk_exp]
    have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast hk2
    have hlogk_pos : 0 < log (k : ℝ) := log_pos hk_gt1
    have hden_pos : 0 < B (n (k + 1)) + M k * t k / 3 := by
      have ht0 : 0 ≤ t k := mul_nonneg (by linarith) (TauCeti.iteratedLogScale_nonneg _)
      have hM0 : 0 ≤ M k := maxBound_nonneg hm0 _
      positivity
    have hexp_ge : (1 + δ / 4) * log (k : ℝ) ≤
        t k ^ 2 / (2 * (B (n (k + 1)) + M k * t k / 3)) := by
      have hden2 : 1 + M k * t k / (3 * B (n (k + 1))) =
          (B (n (k + 1)) + M k * t k / 3) / B (n (k + 1)) := by
        field_simp [hk1_pos.ne']
      have hden3 : B (n (k + 1)) * 3 + M k * t k ≠ 0 := by linarith
      have hrewrite :
          (1 + δ) ^ 2 * (B (n k) / B (n (k + 1))) / (1 + M k * t k / (3 * B (n (k + 1)))) *
              (log (log (B (n k))) / log (k : ℝ)) * log (k : ℝ) =
            t k ^ 2 / (2 * (B (n (k + 1)) + M k * t k / 3)) := by
        rw [htk_sq, hden2]
        field_simp [hk1_pos.ne', hlogk_pos.ne', hden_pos.ne', hden3]
      rw [← hrewrite]
      exact mul_le_mul_of_nonneg_right hc_gt.le hlogk_pos.le
    refine hbern.trans ?_
    rw [show (k : ℝ) ^ (-(1 + δ / 4)) = exp (-(1 + δ / 4) * log (k : ℝ)) by
      rw [rpow_def_of_pos (zero_lt_one.trans hk_gt1)]; ring_nf]
    refine exp_le_exp.mpr ?_
    rw [neg_div]
    linarith
  have hsummable_prob : Summable (fun k ↦ μ.real (E k)) := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hprob_bound
    have hsum_rpow : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + δ / 4))) :=
      Real.summable_nat_rpow.2 (by linarith)
    refine (summable_nat_add_iff K).1 ?_
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hK (k + K) (Nat.le_add_left K k)) ((summable_nat_add_iff K).2 hsum_rpow)
  have hsum_ne_top : ∑' k, μ (E k) ≠ ∞ := by
    have heq : (fun k ↦ μ (E k)) = fun k ↦ ENNReal.ofReal (μ.real (E k)) :=
      funext fun k ↦ by
        simp only [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [heq]
    exact hsummable_prob.tsum_ofReal_ne_top
  have hBC := MeasureTheory.ae_eventually_notMem hsum_ne_top
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
    ((hBtop.comp hn_top).eventually_gt_atTop (exp 1))
  filter_upwards [hBC] with ω hω
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 hω
  set K₀ := max k₀ k₁
  refine limsup_le_of_le (by isBoundedDefault) ?_
  rw [eventually_atTop]
  refine ⟨n K₀, fun j hj ↦ ?_⟩
  have hex_k : ∃ k, K₀ ≤ k ∧ j < n (k + 1) := by
    obtain ⟨k, hk_lt⟩ := Filter.eventually_atTop.1 (hn_top.eventually_gt_atTop j)
    refine ⟨max K₀ k, le_max_left _ _, ?_⟩
    exact hk_lt (max K₀ k + 1) ((le_max_right K₀ k).trans (Nat.le_succ _))
  classical
  let k := Nat.find hex_k
  have hk_spec : K₀ ≤ k ∧ j < n (k + 1) := Nat.find_spec hex_k
  have hnk_le_j : n k ≤ j := by
    rcases hk_spec.1.eq_or_lt with hK_eq | hk_gt
    · rw [← hK_eq]
      exact hj
    · have hk1_ge : K₀ ≤ k - 1 := Nat.le_sub_of_add_le hk_gt
      have hmin : ¬ (K₀ ≤ k - 1 ∧ j < n (k - 1 + 1)) :=
        Nat.find_min hex_k (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hk_gt) zero_lt_one)
      rw [Nat.sub_add_cancel (Nat.one_le_of_lt hk_gt)] at hmin
      exact Nat.le_of_not_lt fun h ↦ hmin ⟨hk1_ge, h⟩
  have hk_k₀ : k₀ ≤ k := (le_max_left k₀ k₁).trans hk_spec.1
  have hk_k₁ : k₁ ≤ k := (le_max_right k₀ k₁).trans hk_spec.1
  have hnot : ω ∉ E k := hk₁ k hk_k₁
  dsimp only [E] at hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
  have hsum_lt : ∑ i ∈ Finset.range j, X i ω < t k := hnot j hk_spec.2.le
  have hBnk_gt : exp 1 < B (n k) := hk₀ k hk_k₀
  have hBnk_le_Bj : B (n k) ≤ B j := hBmono hnk_le_j
  have hBj_gt : exp 1 < B j := hBnk_gt.trans_le hBnk_le_Bj
  have hscale_pos : 0 < TauCeti.iteratedLogScale (B j) := TauCeti.iteratedLogScale_pos hBj_gt
  have hscale_le : TauCeti.iteratedLogScale (B (n k)) ≤ TauCeti.iteratedLogScale (B j) :=
    TauCeti.iteratedLogScale_le_iteratedLogScale hBnk_gt.le hBnk_le_Bj
  have hdiv_le : (∑ i ∈ Finset.range j, X i ω) / TauCeti.iteratedLogScale (B j) ≤
      1 + δ := by
    rw [div_le_iff₀ hscale_pos]
    exact hsum_lt.le.trans (mul_le_mul_of_nonneg_left hscale_le (by linarith))
  exact_mod_cast hdiv_le

private lemma kolmogorov_lil_one_le_limsup {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ n, Measurable (X n))
    (hmean : ∀ n, μ[X n] = 0)
    (hm : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ m n)
    (hB : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = B n)
    (hBtop : Tendsto B atTop atTop)
    (hm_lim : Tendsto (fun n ↦ m n / √(B (n + 1) / log (log (B (n + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, 1 ≤ limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
      TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  obtain ⟨hm0, _, hBmono, _, hBratio⟩ :=
    sq_div_next_tendsto_zero_and_ratio (fun n ↦ (hmeas n).aemeasurable) hm hB hBtop hm_lim
  -- Upper bound on `-X` so that `S (n k) ≥ -2 * scale (B (n k))` eventually a.s.
  have hneg_upper : ∀ᵐ ω ∂μ,
      limsup (fun n ↦ (((∑ i ∈ Finset.range n, (-X i ω)) /
        TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop ≤ 1 := by
    refine kolmogorov_lil_limsup_le_one (X := fun n ω ↦ -X n ω)
      (hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
      (fun n ↦ (hmeas n).neg)
      (fun n ↦ by simp [integral_neg, hmean n])
      (fun n ↦ by filter_upwards [hm n] with ω hω; simpa using hω)
      (fun n ↦ by simp [hB n])
      hBtop hm_lim
  suffices hδ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∀ᵐ ω ∂μ, ((1 - 2 * δ : ℝ) : EReal) ≤
        limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
          TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop by
    have hall : ∀ᵐ ω ∂μ, ∀ r : ℕ,
        ((1 - 2 * ((1 : ℝ) / (r + 5)) : ℝ) : EReal) ≤
          limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
            TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop :=
      ae_all_iff.2 fun r ↦ hδ (1 / (r + 5)) (by positivity) (by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    filter_upwards [hall] with ω hω
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    rcases eq_or_ne y ⊥ with rfl | hy_bot
    · exact bot_le
    · obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, z < 1 ∧ (z : EReal) = y := by
        lift y to ℝ using ⟨(hy.trans_le le_top).ne, hy_bot⟩
        exact ⟨y, by exact_mod_cast hy, rfl⟩
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (1 - z) / 2 by linarith)
      have hle : (z : EReal) ≤ ((1 - 2 * ((1 : ℝ) / (r + 5)) : ℝ) : EReal) := by
        have hr5 : (1 : ℝ) / (r + 5) ≤ (1 : ℝ) / (r + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact_mod_cast (by linarith : z ≤ 1 - 2 * ((1 : ℝ) / (r + 5)))
      exact hle.trans (hω r)
  intro δ hδ0 hδ1
  set C : ℝ := 16 / δ ^ 2
  have hC_gt : 256 < C := by
    dsimp [C]
    rw [lt_div_iff₀ (sq_pos_of_pos hδ0)]
    have hδsq : δ ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith
    linarith
  have hC1 : 1 < C := by linarith
  obtain ⟨n, hn_mono, hn_top, _, hn_div, hn_step⟩ :=
    geom_subseq_spec hBmono hBtop hBratio hC1
  have hn1_top : Tendsto (fun k ↦ n (k + 1)) atTop atTop :=
    hn_top.comp (tendsto_add_atTop_nat 1)
  let V : ℕ → ℝ := fun k ↦ B (n (k + 1)) - B (n k)
  let x : ℕ → ℝ := fun k ↦ (1 - δ) * TauCeti.iteratedLogScale (V k)
  let M : ℕ → ℝ := fun k ↦ maxBound m (n (k + 1))
  let E : ℕ → Set Ω := fun k ↦
    {ω | x k < ∑ i ∈ Finset.Ico (n k) (n (k + 1)), X i ω}
  have hV_div_C : Tendsto (fun k ↦ V k / C ^ k) atTop (𝓝 (C - 1)) := by
    have h1 : Tendsto (fun k ↦ B (n (k + 1)) / C ^ (k + 1) * C - B (n k) / C ^ k) atTop
        (𝓝 (1 * C - 1)) :=
      ((hn_div.comp (tendsto_add_atTop_nat 1)).mul_const C).sub hn_div
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards with k
    rw [pow_succ]
    field_simp [(pow_pos (zero_lt_one.trans hC1) k).ne', (zero_lt_one.trans hC1).ne']
    ring
  have hV_top : Tendsto V atTop atTop := by
    have hpow_top : Tendsto (fun k : ℕ ↦ C ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hC1
    have hmul : Tendsto (fun k ↦ (V k / C ^ k) * C ^ k) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (by linarith : 0 < C - 1) hV_div_C hpow_top
    refine hmul.congr' ?_
    filter_upwards with k
    field_simp [(pow_pos (zero_lt_one.trans hC1) k).ne']
  have hV_ratio_B : Tendsto (fun k ↦ V k / B (n (k + 1))) atTop (𝓝 (1 - C⁻¹)) := by
    have hinv : Tendsto (fun k ↦ 1 - (B (n (k + 1)) / B (n k))⁻¹) atTop (𝓝 (1 - C⁻¹)) :=
      tendsto_const_nhds.sub (hn_step.inv₀ (zero_lt_one.trans hC1).ne')
    refine hinv.congr' ?_
    filter_upwards [(hBtop.comp hn1_top).eventually_gt_atTop 0] with k hk
    dsimp at hk
    simp only [V, inv_div]
    rw [sub_div, div_self hk.ne']
  have hll_V_k : Tendsto (fun k ↦ log (log (V k)) / log (k : ℝ)) atTop (𝓝 1) :=
    tendsto_log_log_div_log_of_div_rpow hC1 (by linarith) hV_div_C
  have hll_B1_k : Tendsto (fun k ↦ log (log (B (n (k + 1)))) / log (k : ℝ)) atTop (𝓝 1) := by
    have hdiv1 : Tendsto (fun k ↦ B (n (k + 1)) / C ^ k) atTop (𝓝 C) := by
      have h1 := (hn_div.comp (tendsto_add_atTop_nat 1)).mul_const C
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards with k
      dsimp [Function.comp_def]
      rw [pow_succ]
      field_simp [(pow_pos (zero_lt_one.trans hC1) k).ne', (zero_lt_one.trans hC1).ne']
    exact tendsto_log_log_div_log_of_div_rpow hC1 (zero_lt_one.trans hC1) hdiv1
  have hll_B_k : Tendsto (fun k ↦ log (log (B (n k))) / log (k : ℝ)) atTop (𝓝 1) :=
    tendsto_log_log_div_log_of_div_rpow hC1 zero_lt_one hn_div
  have hM_lim_B1 : Tendsto (fun k ↦ M k / √(B (n (k + 1)) / log (log (B (n (k + 1))))))
      atTop (𝓝 0) :=
    maxBound_div_sqrt_tendsto_zero hm0 hBmono hBtop hm_lim hn1_top
  -- Compute `ω_k = x_k * M_k / V_k → 0` and `λ_k = x_k^2 / V_k → ∞`, so `ε_k → 0`.
  have hlam_top : Tendsto (fun k ↦ x k ^ 2 / V k) atTop atTop := by
    have hc : 0 < 2 * (1 - δ) ^ 2 := by
      have : 0 < 1 - δ := by linarith
      positivity
    have htop : Tendsto (fun k ↦ 2 * (1 - δ) ^ 2 * log (log (V k))) atTop atTop :=
      ((tendsto_log_atTop.comp tendsto_log_atTop).comp hV_top).const_mul_atTop hc
    refine htop.congr' ?_
    filter_upwards [hV_top.eventually_ge_atTop (exp 1)] with k hk
    have hk0 : 0 < V k := (exp_pos 1).trans_le hk
    simp only [x, mul_pow, TauCeti.sq_iteratedLogScale hk]
    field_simp [hk0.ne']
  have homega_lim : Tendsto (fun k ↦ x k * M k / V k) atTop (𝓝 0) := by
    have hV_ll_ratio : Tendsto (fun k ↦
        √(B (n (k + 1)) / log (log (B (n (k + 1))))) / √(V k / log (log (V k))))
        atTop (𝓝 (√(1 / (1 - C⁻¹)))) := by
      have hratio_ll : Tendsto (fun k ↦ log (log (V k)) / log (log (B (n (k + 1))))) atTop
          (𝓝 1) := by
        simpa [div_eq_mul_inv] using (hll_V_k.div hll_B1_k one_ne_zero).congr' (by
          filter_upwards
            [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
            with k hk
          dsimp at hk ⊢
          field_simp [hk.ne'])
      have hinner : Tendsto (fun k ↦
          (B (n (k + 1)) / log (log (B (n (k + 1))))) / (V k / log (log (V k)))) atTop
          (𝓝 (1 / (1 - C⁻¹))) := by
        have hC_lt : C⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC1
        have hBV := (hV_ratio_B.inv₀ (by linarith)).mul hratio_ll
        rw [mul_one, ← one_div] at hBV
        refine hBV.congr' ?_
        filter_upwards [(hBtop.comp hn1_top).eventually_gt_atTop (exp (exp 1)),
          hV_top.eventually_gt_atTop (exp (exp 1))] with k hB1 hV1
        have hB1_ll : 0 < log (log (B (n (k + 1)))) := by
          have : 1 < log (log (B (n (k + 1)))) := by
            simpa using log_lt_log (exp_pos 1) (by simpa using log_lt_log (exp_pos _) hB1)
          linarith
        have hV1_ll : 0 < log (log (V k)) := by
          have : 1 < log (log (V k)) := by
            simpa using log_lt_log (exp_pos 1) (by simpa using log_lt_log (exp_pos _) hV1)
          linarith
        have hV_pos : 0 < V k := (exp_pos _).trans hV1
        field_simp [hB1_ll.ne', hV1_ll.ne', hV_pos.ne']
      refine (continuous_sqrt.tendsto _ |>.comp hinner).congr' ?_
      filter_upwards [(hBtop.comp hn1_top).eventually_gt_atTop (exp (exp 1)),
        hV_top.eventually_gt_atTop (exp (exp 1))] with k hB1 _
      have h1 : 0 ≤ B (n (k + 1)) / log (log (B (n (k + 1)))) := by
        have : 1 < log (log (B (n (k + 1)))) := by
          simpa using log_lt_log (exp_pos 1) (by simpa using log_lt_log (exp_pos _) hB1)
        exact div_nonneg ((exp_pos _).trans hB1).le (by linarith)
      dsimp only [Function.comp_def]
      exact sqrt_div h1 _
    have hprod : Tendsto (fun k ↦ (1 - δ) * √2 *
        (M k / √(B (n (k + 1)) / log (log (B (n (k + 1)))))) *
        (√(B (n (k + 1)) / log (log (B (n (k + 1))))) / √(V k / log (log (V k)))))
        atTop (𝓝 ((1 - δ) * √2 * 0 * √(1 / (1 - C⁻¹)))) :=
      ((tendsto_const_nhds.mul hM_lim_B1).mul hV_ll_ratio)
    simp only [mul_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [(hBtop.comp hn1_top).eventually_gt_atTop (exp (exp 1)),
      hV_top.eventually_gt_atTop (exp (exp 1))] with k hB1 hV1
    have hB1_pos : 0 < B (n (k + 1)) := (exp_pos _).trans hB1
    have hB1_ll : 1 < log (log (B (n (k + 1)))) := by
      simpa using log_lt_log (exp_pos 1) (by simpa using log_lt_log (exp_pos _) hB1)
    have hV1_pos : 0 < V k := (exp_pos _).trans hV1
    have hV1_ll : 1 < log (log (V k)) := by
      simpa using log_lt_log (exp_pos 1) (by simpa using log_lt_log (exp_pos _) hV1)
    have hφB_pos : 0 < √(B (n (k + 1)) / log (log (B (n (k + 1))))) :=
      sqrt_pos.mpr (div_pos hB1_pos (zero_lt_one.trans hB1_ll))
    have hφV_pos : 0 < √(V k / log (log (V k))) :=
      sqrt_pos.mpr (div_pos hV1_pos (zero_lt_one.trans hV1_ll))
    have hx_eq : x k / V k = (1 - δ) * √2 / √(V k / log (log (V k))) := by
      rw [div_eq_div_iff hV1_pos.ne' hφV_pos.ne']
      dsimp [x]
      rw [TauCeti.iteratedLogScale_def, mul_assoc, ← sqrt_mul (by positivity)]
      have heq : 2 * V k * log (log (V k)) * (V k / log (log (V k))) = 2 * V k ^ 2 := by
        field_simp [(zero_lt_one.trans hV1_ll).ne']
      rw [heq, sqrt_mul (by positivity), sqrt_sq hV1_pos.le]
      ring
    calc (1 - δ) * √2 * (M k / √(B (n (k + 1)) / log (log (B (n (k + 1)))))) *
          (√(B (n (k + 1)) / log (log (B (n (k + 1))))) / √(V k / log (log (V k))))
        = M k * ((1 - δ) * √2 / √(V k / log (log (V k)))) := by
          field_simp [hφB_pos.ne', hφV_pos.ne']
      _ = M k * (x k / V k) := by rw [hx_eq]
      _ = x k * M k / V k := by ring
  let εk : ℕ → ℝ := fun k ↦ TauCeti.kolmogorovEpsilon (x k * M k / V k) (x k ^ 2 / V k)
  have hεk_lim : Tendsto εk atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun k ↦ log (x k ^ 2 / V k) / (x k ^ 2 / V k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, ← div_eq_mul_inv] using
        (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlam_top)
    have h1 : Tendsto (fun k ↦ 32 * √(log (x k ^ 2 / V k) / (x k ^ 2 / V k))) atTop (𝓝 0) :=
      by simpa using (continuous_sqrt.tendsto _ |>.comp hlog_div).const_mul 32
    have h2 : Tendsto (fun k ↦ 64 * √(x k * M k / V k)) atTop (𝓝 0) := by
      simpa using (continuous_sqrt.tendsto _ |>.comp homega_lim).const_mul 64
    simpa [εk, TauCeti.kolmogorovEpsilon_def] using h1.max h2
  have hdiv_prob : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / k < μ.real (E k) := by
    have hcoeff : Tendsto (fun k ↦
        (1 - δ) ^ 2 * (1 + εk k) * (log (log (V k)) / log (k : ℝ))) atTop
        (𝓝 ((1 - δ) ^ 2)) := by
      simpa using (((hεk_lim.const_add 1).const_mul ((1 - δ) ^ 2)).mul hll_V_k)
    have h1d2 : (1 - δ) ^ 2 < 1 := by nlinarith
    filter_upwards [hV_top.eventually_gt_atTop (exp 1), hlam_top.eventually_ge_atTop 2,
      hεk_lim.eventually_le_const zero_lt_one, hcoeff.eventually (Iio_mem_nhds h1d2),
      eventually_ge_atTop 2] with k hV_exp hlam2 hε1 hcoeff1 hk2
    have hx_pos : 0 < x k := mul_pos (by linarith) (TauCeti.iteratedLogScale_pos hV_exp)
    have hV_sum : ∑ i ∈ Finset.Ico (n k) (n (k + 1)), ∫ ω, X i ω ^ 2 ∂μ = V k := by
      have hsum := Finset.sum_range_add_sum_Ico (fun i ↦ ∫ ω, X i ω ^ 2 ∂μ)
        (hn_mono (Nat.le_succ k))
      rw [hB (n k), hB (n (k + 1))] at hsum
      dsimp [V]
      linarith
    have hkol := hindep.kolmogorov_lower_exponential_bound
      (s := Finset.Ico (n k) (n (k + 1))) (M := M k) (B := V k) (x := x k)
      (fun i _ ↦ (hmeas i).aemeasurable) (fun i _ ↦ hmean i)
      (fun i hi ↦ by
        filter_upwards [hm i] with ω hω
        exact hω.trans (le_maxBound (Finset.mem_Ico.mp hi).2))
      hV_sum hx_pos hlam2 hε1
    have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast hk2
    have hlogk_pos : 0 < log (k : ℝ) := log_pos hk_gt1
    have hV_pos : 0 < V k := (exp_pos 1).trans hV_exp
    have hexp_le : x k ^ 2 / (2 * V k) * (1 + εk k) ≤ log (k : ℝ) := by
      have hx_sq : x k ^ 2 = (1 - δ) ^ 2 * (2 * V k * log (log (V k))) := by
        simp only [x, mul_pow, TauCeti.sq_iteratedLogScale hV_exp.le]
      have hrew : x k ^ 2 / (2 * V k) * (1 + εk k) =
          (1 - δ) ^ 2 * (1 + εk k) * (log (log (V k)) / log (k : ℝ)) * log (k : ℝ) := by
        rw [hx_sq]
        field_simp [hV_pos.ne', hlogk_pos.ne']
      rw [hrew]
      calc (1 - δ) ^ 2 * (1 + εk k) * (log (log (V k)) / log (k : ℝ)) * log (k : ℝ)
          ≤ 1 * log (k : ℝ) := mul_le_mul_of_nonneg_right hcoeff1.le hlogk_pos.le
        _ = log (k : ℝ) := one_mul _
    have h1k_le : (1 : ℝ) / k ≤ exp (-(x k ^ 2 / (2 * V k)) * (1 + εk k)) := by
      rw [show (1 : ℝ) / k = exp (-log (k : ℝ)) by
        rw [exp_neg, exp_log (zero_lt_one.trans hk_gt1), one_div]]
      exact exp_le_exp.mpr (by linarith)
    exact h1k_le.trans_lt hkol
  have hsum_top : (∑' k, μ (E k)) = ∞ := by
    by_contra hne
    have hsum_real : Summable (fun k ↦ μ.real (E k)) := by
      simpa only [measureReal_def] using ENNReal.summable_toReal hne
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hdiv_prob
    have h1k : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + K : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ by simpa [Nat.cast_add] using (hK (k + K) (Nat.le_add_left K k)).le)
        ((summable_nat_add_iff K).2 hsum_real)
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff K).1 h1k)
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ hmeas i)
  have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ Set.Ico (n k) (n (k + 1))) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (le_of_not_gt hlt) hjk.symm)).symm
    refine Set.disjoint_left.2 fun i hij hik ↦ ?_
    exact (lt_of_lt_of_le hij.2 (hn_mono hlt)).not_ge hik.1
  have hE_indep : iIndepSet E μ := by
    have hind_block := hindep.iIndep_blockSigma (fun j i _ ↦ hmeas i) hdisj
    refine hind_block.iIndepSets'.iIndepSet_of_mem (fun k ↦ ?_) hE_meas
    dsimp only [E]
    exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun i hi ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_Ico.mp hi))
  have hlimsup_one : μ (limsup E atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hE_meas hE_indep hsum_top
  have hae_io : ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, ω ∈ E k := by
    rw [ae_iff]
    have hcomp : {ω | ¬ ∃ᶠ k in atTop, ω ∈ E k} = (limsup E atTop)ᶜ := by
      ext ω
      simp [mem_limsup_iff_frequently_mem]
    have hlimsup_meas : MeasurableSet (limsup E atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦
        MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hE_meas k
    rw [hcomp, measure_compl hlimsup_meas (measure_ne_top _ _), hlimsup_one,
      measure_univ, tsub_self]
  -- Lower bound on the ratio at `n (k + 1)` from `ω ∈ E k` and `-X` upper bound.
  have hratio_lim : Tendsto (fun k ↦
      (1 - δ) * (TauCeti.iteratedLogScale (V k) / TauCeti.iteratedLogScale (B (n (k + 1)))) -
        2 * (TauCeti.iteratedLogScale (B (n k)) / TauCeti.iteratedLogScale (B (n (k + 1)))))
      atTop (𝓝 ((1 - δ) * √(1 - C⁻¹) - 2 * √C⁻¹)) := by
    have hscale_V : Tendsto (fun k ↦
        TauCeti.iteratedLogScale (V k) / TauCeti.iteratedLogScale (B (n (k + 1))))
        atTop (𝓝 (√(1 - C⁻¹))) := by
      have hll_ratio : Tendsto (fun k ↦ log (log (V k)) / log (log (B (n (k + 1))))) atTop
          (𝓝 1) := by
        simpa [div_eq_mul_inv] using (hll_V_k.div hll_B1_k one_ne_zero).congr' (by
          filter_upwards
            [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
            with k hk
          dsimp at hk ⊢
          field_simp [hk.ne'])
      have hprod := continuous_sqrt.tendsto _ |>.comp (hV_ratio_B.mul hll_ratio)
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [hV_top.eventually_ge_atTop (exp 1),
        (hBtop.comp hn1_top).eventually_gt_atTop (exp 1)] with k hVk hB1k
      have hV_pos : 0 < V k := (exp_pos 1).trans_le hVk
      have hB1_pos : 0 < B (n (k + 1)) := (exp_pos 1).trans hB1k
      have hll_Vk : 0 ≤ log (log (V k)) := log_nonneg (by simpa using log_le_log (exp_pos 1) hVk)
      have hll_pos : 0 < log (log (B (n (k + 1)))) :=
        log_pos (by simpa using log_lt_log (exp_pos 1) hB1k)
      dsimp only [Function.comp_def]
      rw [TauCeti.iteratedLogScale_def, TauCeti.iteratedLogScale_def,
        ← sqrt_div (by positivity)]
      congr 1
      field_simp [hB1_pos.ne', hll_pos.ne']
    have hscale_B : Tendsto (fun k ↦
        TauCeti.iteratedLogScale (B (n k)) / TauCeti.iteratedLogScale (B (n (k + 1))))
        atTop (𝓝 (√C⁻¹)) := by
      have hll_ratio : Tendsto (fun k ↦ log (log (B (n k))) / log (log (B (n (k + 1))))) atTop
          (𝓝 1) := by
        simpa [div_eq_mul_inv] using (hll_B_k.div hll_B1_k one_ne_zero).congr' (by
          filter_upwards
            [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
            with k hk
          dsimp at hk ⊢
          field_simp [hk.ne'])
      have hrat : Tendsto (fun k ↦ B (n k) / B (n (k + 1))) atTop (𝓝 C⁻¹) := by
        simpa using hn_step.inv₀ (zero_lt_one.trans hC1).ne'
      have hprod := continuous_sqrt.tendsto _ |>.comp (hrat.mul hll_ratio)
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [(hBtop.comp hn_top).eventually_ge_atTop (exp 1),
        (hBtop.comp hn1_top).eventually_gt_atTop (exp 1)] with k hBk hB1k
      have hBk_pos : 0 < B (n k) := (exp_pos 1).trans_le hBk
      have hB1_pos : 0 < B (n (k + 1)) := (exp_pos 1).trans hB1k
      have hll_Bk : 0 ≤ log (log (B (n k))) :=
        log_nonneg (by simpa using log_le_log (exp_pos 1) hBk)
      have hll_pos : 0 < log (log (B (n (k + 1)))) :=
        log_pos (by simpa using log_lt_log (exp_pos 1) hB1k)
      dsimp only [Function.comp_def]
      rw [TauCeti.iteratedLogScale_def, TauCeti.iteratedLogScale_def,
        ← sqrt_div (by positivity)]
      congr 1
      field_simp [hB1_pos.ne', hll_pos.ne']
    exact (hscale_V.const_mul (1 - δ)).sub (hscale_B.const_mul 2)
  have hlim_gt : 1 - 2 * δ < (1 - δ) * √(1 - C⁻¹) - 2 * √C⁻¹ := by
    have hC0 : 0 ≤ C := by linarith
    have h1C0 : 0 ≤ 1 - C⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hC1.le)
    have h1C1 : 1 - C⁻¹ ≤ 1 := by linarith [inv_nonneg.2 hC0]
    have hsqrt1 : 1 - C⁻¹ ≤ √(1 - C⁻¹) := by
      calc 1 - C⁻¹ = √((1 - C⁻¹) ^ 2) := (sqrt_sq h1C0).symm
        _ ≤ √(1 - C⁻¹) := sqrt_le_sqrt (by nlinarith)
    have hsqrtC : √C = 4 / δ := by
      have : C = (4 / δ) ^ 2 := by simp only [C]; ring
      rw [this, sqrt_sq (by positivity)]
    have hinv_sqrt : √C⁻¹ = δ / 4 := by
      rw [sqrt_inv, hsqrtC]; field_simp
    have hC_inv_le : C⁻¹ ≤ δ / 4 := by
      have : C⁻¹ = δ ^ 2 / 16 := by simp only [C, inv_div]
      rw [this]
      nlinarith
    nlinarith [hsqrt1, hinv_sqrt, hC_inv_le]
  filter_upwards [hae_io, hneg_upper] with ω hω_io hω_neg
  have hneg_ev : ∀ᶠ m in atTop,
      -2 * TauCeti.iteratedLogScale (B m) ≤ ∑ i ∈ Finset.range m, X i ω := by
    have hlt2 : ∀ᶠ m in atTop,
        (((∑ i ∈ Finset.range m, (-X i ω)) / TauCeti.iteratedLogScale (B m) : ℝ) : EReal) <
          ((2 : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt
        (hω_neg.trans_lt (by exact_mod_cast (by norm_num : (1 : ℝ) < 2)))
    filter_upwards [hlt2, hBtop.eventually_gt_atTop (exp 1)] with m hm2 hmB
    have hscale_pos : 0 < TauCeti.iteratedLogScale (B m) := TauCeti.iteratedLogScale_pos hmB
    have h2 : (∑ i ∈ Finset.range m, (-X i ω)) / TauCeti.iteratedLogScale (B m) < 2 := by
      exact_mod_cast hm2
    rw [Finset.sum_neg_distrib, neg_div, neg_lt] at h2
    have h2' := mul_lt_mul_of_pos_right h2 hscale_pos
    rw [div_mul_cancel₀ _ hscale_pos.ne'] at h2'
    linarith
  have hfreq : ∃ᶠ k in atTop,
      1 - 2 * δ < (∑ i ∈ Finset.range (n (k + 1)), X i ω) /
        TauCeti.iteratedLogScale (B (n (k + 1))) := by
    have hgood : ∀ᶠ k in atTop,
        -2 * TauCeti.iteratedLogScale (B (n k)) ≤ ∑ i ∈ Finset.range (n k), X i ω ∧
        exp 1 < B (n (k + 1)) ∧
        1 - 2 * δ <
          (1 - δ) * (TauCeti.iteratedLogScale (V k) / TauCeti.iteratedLogScale (B (n (k + 1)))) -
            2 * (TauCeti.iteratedLogScale (B (n k)) / TauCeti.iteratedLogScale (B (n (k + 1)))) :=
      (hn_top.eventually hneg_ev).and
        (((hBtop.comp hn1_top).eventually_gt_atTop (exp 1)).and
          (hratio_lim.eventually (Ioi_mem_nhds hlim_gt)))
    refine (hω_io.and_eventually hgood).mono fun k ⟨hkE, hnegk, hBk1, hratk⟩ ↦ ?_
    have hscale_pos : 0 < TauCeti.iteratedLogScale (B (n (k + 1))) :=
      TauCeti.iteratedLogScale_pos hBk1
    have hsplit : ∑ i ∈ Finset.range (n (k + 1)), X i ω =
        ∑ i ∈ Finset.range (n k), X i ω + ∑ i ∈ Finset.Ico (n k) (n (k + 1)), X i ω :=
      (Finset.sum_range_add_sum_Ico (fun i ↦ X i ω) (hn_mono (Nat.le_succ k))).symm
    have hsum_gt : x k + (-2 * TauCeti.iteratedLogScale (B (n k))) <
        ∑ i ∈ Finset.range (n (k + 1)), X i ω := by
      rw [hsplit]
      linarith [hnegk, show x k < ∑ i ∈ Finset.Ico (n k) (n (k + 1)), X i ω from hkE]
    have hdiv_gt : (x k + -2 * TauCeti.iteratedLogScale (B (n k))) /
        TauCeti.iteratedLogScale (B (n (k + 1))) <
        (∑ i ∈ Finset.range (n (k + 1)), X i ω) / TauCeti.iteratedLogScale (B (n (k + 1))) :=
      div_lt_div_of_pos_right hsum_gt hscale_pos
    refine hratk.trans (lt_of_eq_of_lt ?_ hdiv_gt)
    simp only [x]
    ring
  exact le_limsup_of_frequently_le
    (hn1_top.frequently (hfreq.mono fun k hk ↦ by exact_mod_cast hk.le))

private lemma kolmogorov_lil_measurable {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ n, Measurable (X n))
    (hmean : ∀ n, μ[X n] = 0)
    (hm : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ m n)
    (hB : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = B n)
    (hBtop : Tendsto B atTop atTop)
    (hm_lim : Tendsto (fun n ↦ m n / √(B (n + 1) / log (log (B (n + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ,
      limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop = -1 := by
  have h_pos_le := kolmogorov_lil_limsup_le_one hindep hmeas hmean hm hB hBtop hm_lim
  have h_pos_ge := kolmogorov_lil_one_le_limsup hindep hmeas hmean hm hB hBtop hm_lim
  have hindep_neg : iIndepFun (fun n ω ↦ -X n ω) μ :=
    hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hmeas_neg : ∀ n, Measurable (fun ω ↦ -X n ω) := fun n ↦ (hmeas n).neg
  have hmean_neg : ∀ n, μ[fun ω ↦ -X n ω] = 0 := fun n ↦ by simp [integral_neg, hmean n]
  have hm_neg : ∀ n, ∀ᵐ ω ∂μ, |(-X n ω)| ≤ m n := fun n ↦ by
    filter_upwards [hm n] with ω hω; simpa using hω
  have hB_neg : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, (-X i ω) ^ 2 ∂μ = B n := fun n ↦ by
    simp [hB n]
  have h_neg_le := kolmogorov_lil_limsup_le_one hindep_neg hmeas_neg hmean_neg hm_neg hB_neg
    hBtop hm_lim
  have h_neg_ge := kolmogorov_lil_one_le_limsup hindep_neg hmeas_neg hmean_neg hm_neg hB_neg
    hBtop hm_lim
  filter_upwards [h_pos_le, h_pos_ge, h_neg_le, h_neg_ge] with ω h1 h2 h3 h4
  refine ⟨le_antisymm h1 h2, ?_⟩
  have hneg_seq : (fun n ↦ (((∑ i ∈ Finset.range n, (-X i ω)) /
      TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) =
      -(fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) := by
    ext n
    simp [Finset.sum_neg_distrib, neg_div, EReal.coe_neg]
  have hneg_eq : limsup (-(fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
      TauCeti.iteratedLogScale (B n) : ℝ) : EReal))) atTop = 1 := by
    rw [← hneg_seq]
    exact le_antisymm h3 h4
  rw [← neg_neg (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
    TauCeti.iteratedLogScale (B n) : ℝ) : EReal)), EReal.liminf_neg, hneg_eq]

/-- **Kolmogorov's law of the iterated logarithm.** Let `X n`, `n ∈ ℕ`, be independent, almost
everywhere measurable and centred random variables with `|X n| ≤ m n` almost surely, and let
`B n = ∑ i < n, E[X i ^ 2]`. If `B n → ∞` and
`m n / √(B (n + 1) / log log B (n + 1)) → 0`, then almost surely
`limsup_n (∑ i < n, X i / √(2 B n log log B n)) = 1` and
`liminf_n (∑ i < n, X i / √(2 B n log log B n)) = -1`. -/
theorem kolmogorov_lil {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}
    (hindep : iIndepFun X μ)
    (hmeas : ∀ n, AEMeasurable (X n) μ)
    (hmean : ∀ n, μ[X n] = 0)
    (hm : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ m n)
    (hB : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = B n)
    (hBtop : Tendsto B atTop atTop)
    (hm_lim : Tendsto (fun n ↦ m n / √(B (n + 1) / log (log (B (n + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ,
      limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        TauCeti.iteratedLogScale (B n) : ℝ) : EReal)) atTop = -1 := by
  let Y : ℕ → Ω → ℝ := fun n ↦ (hmeas n).mk (X n)
  have hY_ae : ∀ n, X n =ᵐ[μ] Y n := fun n ↦ (hmeas n).ae_eq_mk
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ (hmeas n).measurable_mk
  have hY_indep : iIndepFun Y μ := hindep.congr hY_ae
  have hY_mean : ∀ n, μ[Y n] = 0 := fun n ↦ by
    rw [← integral_congr_ae (hY_ae n), hmean n]
  have hY_m : ∀ n, ∀ᵐ ω ∂μ, |Y n ω| ≤ m n := fun n ↦ by
    filter_upwards [hm n, hY_ae n] with ω hω heq
    simpa [heq] using hω
  have hY_B : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, Y i ω ^ 2 ∂μ = B n := fun n ↦ by
    refine (Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_).trans (hB n)
    filter_upwards [(hY_ae i).symm] with ω hω
    simp [hω]
  have hY_lil := kolmogorov_lil_measurable hY_indep hY_meas hY_mean hY_m hY_B hBtop hm_lim
  have hall_ae : ∀ᵐ ω ∂μ, ∀ n, X n ω = Y n ω := ae_all_iff.2 hY_ae
  filter_upwards [hY_lil, hall_ae] with ω hω heq
  have hsum_eq : ∀ n, ∑ i ∈ Finset.range n, X i ω = ∑ i ∈ Finset.range n, Y i ω :=
    fun n ↦ Finset.sum_congr rfl fun i _ ↦ heq i
  simpa only [hsum_eq] using hω

/-- **Khinchin's law of the iterated logarithm.** Let `X n`, `n ∈ ℕ`, be independent Rademacher
random variables (`TauCeti.Probability.rademacherMeasure`). Then almost surely
`limsup_n (∑ i < n, X i / √(2 n log log n)) = 1` and
`liminf_n (∑ i < n, X i / √(2 n log log n)) = -1`. -/
theorem khinchin_lil {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ)
    (hlaw : ∀ n, HasLaw (X n) TauCeti.Probability.rademacherMeasure μ) :
    ∀ᵐ ω ∂μ,
      limsup (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        √(2 * (n : ℝ) * log (log n)) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n ↦ (((∑ i ∈ Finset.range n, X i ω) /
        √(2 * (n : ℝ) * log (log n)) : ℝ) : EReal)) atTop = -1 := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  have hmeas : ∀ n, AEMeasurable (X n) μ := fun n ↦ (hlaw n).aemeasurable
  have hmean : ∀ n, μ[X n] = 0 := fun n ↦ by
    rw [(hlaw n).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hm : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ 1 := fun n ↦ by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hlaw n).map_eq] with ω hω
    rcases hω with h | h <;> simp [h]
  have hB : ∀ n, ∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ = (n : ℝ) := fun n ↦ by
    have hsq : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1 := fun i ↦ by
      have hvar : Var[X i; μ] = 1 := by
        rw [(hlaw i).variance_eq, TauCeti.Probability.variance_id_rademacherMeasure]
      rw [variance_eq_integral (hmeas i), hmean i] at hvar
      simpa using hvar
    simp [hsq]
  have hm_lim : Tendsto (fun n : ℕ ↦
      (1 : ℝ) / √(((n + 1 : ℕ) : ℝ) / log (log ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦
        √(((n + 1 : ℕ) : ℝ) / log (log ((n + 1 : ℕ) : ℝ)))) atTop atTop :=
      tendsto_sqrt_atTop.comp (TauCeti.tendsto_div_log_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    exact tendsto_const_nhds.div_atTop htop
  simpa only [TauCeti.iteratedLogScale_def] using
    kolmogorov_lil hindep hmeas hmean hm hB tendsto_natCast_atTop_atTop hm_lim

end ProbabilityTheory.iIndepFun
