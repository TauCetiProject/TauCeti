/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Bernstein.Maximal
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The upper half of Kolmogorov's law of the iterated logarithm

Let `X 0, X 1, …` be independent real random variables with mean `0`, let
`S n = ∑ i < n, X i` and let `B n = ∑ i < n, E[X i ^ 2]` be the variance of `S n`. Kolmogorov's
law of the iterated logarithm says that if `B n → ∞` and `|X n| ≤ m n` for constants with
`m n = o(√(B (n + 1) / log (log (B (n + 1)))))`, then almost surely the upper and lower limits
of `S n / √(2 * B n * log (log (B n)))` are `1` and `-1`. This file proves the inequalities
`limsup ≤ 1` and `-1 ≤ liminf`; the first needs only the upper bounds `X n ≤ m n`, the second
only the lower bounds `-m n ≤ X n`. Unlike
`ProbabilityTheory.iIndepFun.ae_eventually_sum_le_mul_sqrt_two_mul_log_log`, which assumes
uniformly bounded second moments and normalises by `√(2 * n * log (log n))`, the variances `B n`
here may grow at any rate: the blocks are cut by the values of `B`, not by the index.

The proof is Kolmogorov's. Fix `c > 1` and `1 < θ < c`. For each `j` consider the event that
some `n` with `θ ^ j ≤ B n < θ ^ (j + 1)` has `S n ≥ c * √(2 * B n * log (log (B n)))`. All such
`n` are at most the last index `N` with `B N < θ ^ (j + 1)`, and the summands `X i`, `i < N`,
are bounded by `η * √(θ ^ (j + 1) / log (log (θ ^ (j + 1))))` with `η` as small as we like
(`TauCeti.eventually_forall_le_mul_sqrt_div_log_log`). The maximal Bernstein inequality
(`ProbabilityTheory.iIndepFun.measureReal_exists_partialSum_ge_le_of_ae_le`) then bounds the
probability of the event by `(j * log θ) ^ (-ρ)` with `ρ = c ^ 2 / θ ^ 2 > 1`, and the first
Borel–Cantelli lemma shows that almost surely only finitely many of these events occur.

Upper and lower limits are taken in `EReal`, where an unbounded sequence has upper limit `⊤`.

## Main results

* `ProbabilityTheory.iIndepFun.ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log`: for every
  `c > 1`, almost surely `S n < c * √(2 * B n * log (log (B n)))` for all large `n`;
* `TauCeti.Probability.ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one`: almost surely
  the upper limit of `S n / √(2 * B n * log (log (B n)))` is at most `1`;
* `TauCeti.Probability.ae_neg_one_le_liminf_sum_div_sqrt_two_mul_variance_log_log`: almost
  surely its lower limit is at least `-1`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135: conditions I and II on p. 126, and the upper half in §2, pp. 132–133.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
open TauCeti.Probability (partialSum partialSum_apply)

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}

/-- **One variance block of Kolmogorov's upper bound.** Let `X` be independent with mean `0`,
`X k ≤ m k`, and variances of partial sums `B n → ∞`. Let `1 ≤ s`, `c ≥ 0` and `β > 0`,
and suppose `m k ≤ β` whenever `B (k + 1) < u`. Then, with `ε = c * √(2 * s * log (log s))`, the
probability that some `n` with `s ≤ B n < u` has `c * √(2 * B n * log (log (B n))) ≤ S n` is at
most `exp (-ε ^ 2 / (2 * (u + β * ε / 3)))`. -/
private theorem measureReal_exists_mul_sqrt_two_mul_log_log_le_sum_le (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, X k ω ≤ m k)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    {s u β c : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c) (hβ : 0 < β)
    (hmβ : ∀ k, B (k + 1) < u → m k ≤ β) :
    P.real {ω | ∃ n, s ≤ B n ∧ B n < u ∧
        c * √(2 * B n * log (log (B n))) ≤ ∑ i ∈ range n, X i ω} ≤
      exp (-(c * √(2 * s * log (log s))) ^ 2 /
        (2 * (u + β * (c * √(2 * s * log (log s))) / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hBnonneg (n : ℕ) : 0 ≤ B n :=
    hB n ▸ sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  -- If `u ≤ 0`, no `n` has `B n < u`.
  rcases le_or_gt u 0 with hu | hu
  · refine (measureReal_mono (s₂ := ∅) fun ω hω ↦ ?_).trans (by simp [exp_nonneg])
    obtain ⟨n, -, hnu, -⟩ := hω
    exact (hBnonneg n).not_gt (hnu.trans_le hu)
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n ↦ by
    rw [hB, hB, sum_range_succ]
    exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)
  -- `N` is the last index with `B N < u`; it exists since `B 0 = 0 < u` and `B → ∞`.
  obtain ⟨N, hNu, hN⟩ : ∃ N, B N < u ∧ ∀ n, B n < u → n ≤ N := by
    have hex : ∃ n, u ≤ B (n + 1) :=
      ((hBtop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop u).exists
    refine ⟨Nat.find hex, ?_, fun n hn ↦ not_lt.1 fun hlt ↦
      (Nat.find_spec hex).not_gt (hn.trans_le' (hBmono hlt))⟩
    rcases h : Nat.find hex with _ | j
    · rwa [hB, range_zero, sum_empty]
    · exact not_le.1 (Nat.find_min hex (by omega : j < Nat.find hex))
  set ε := c * √(2 * s * log (log s))
  have hε : 0 ≤ ε := by positivity
  have hXb : ∀ i < N, ∀ᵐ ω ∂P, X i ω ≤ β := fun i hi ↦ (hb i).mono fun ω hω ↦
    hω.trans (hmβ i ((hBmono (by omega : i + 1 ≤ N)).trans_lt hNu))
  -- Every such `n` is at most `N`, and there `S n` reaches `ε`, since `s ≤ B n`.
  have hsub : {ω | ∃ n, s ≤ B n ∧ B n < u ∧
      c * √(2 * B n * log (log (B n))) ≤ ∑ i ∈ range n, X i ω} ⊆
        {ω | ∃ k ≤ N, ε ≤ partialSum X k ω} := by
    rintro ω ⟨n, hsn, hnu, hn⟩
    refine ⟨n, hN n hnu, le_trans (mul_le_mul_of_nonneg_left ?_ hc) (by rwa [partialSum_apply])⟩
    simpa using TauCeti.sqrt_two_mul_log_log_le_mul_of_le zero_le_one le_rfl hs
      (by rwa [one_pow, one_mul])
  refine (measureReal_mono hsub).trans ((h_indep.measureReal_exists_partialSum_ge_le_of_ae_le
    (fun i _ ↦ hX i) (fun i _ ↦ hmean i) hXb hε).trans (exp_le_exp.2 ?_))
  rw [← hB N]
  rcases hε.eq_or_lt with h0 | hpos
  · simp [← h0]
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg ε)
    (mul_pos two_pos (add_pos_of_nonneg_of_pos (hBnonneg N) (by positivity))) (by linarith)

/-- **The bound for one geometric variance block.** Under the hypotheses of
`ProbabilityTheory.iIndepFun.measureReal_exists_mul_sqrt_two_mul_log_log_le_sum_le`, let
`θ > 1`, `c > 0` and `η * c = θ - 1`, `θ ^ j ≥ exp (exp 1)` and `j ≥ 1`, and suppose
`m k ≤ η * √(θ ^ (j + 1) / log (log (θ ^ (j + 1))))` whenever `B (k + 1) ≤ θ ^ (j + 1)`. Then the
probability that some `n` with `θ ^ j ≤ B n < θ ^ (j + 1)` has
`c * √(2 * B n * log (log (B n))) ≤ S n` is at most `(j * log θ) ^ (-(c ^ 2 / θ ^ 2))`. -/
private theorem measureReal_exists_mul_sqrt_two_mul_log_log_le_sum_le_rpow
    (h_indep : iIndepFun X P) (hX : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, X k ω ≤ m k)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    {θ c η : ℝ} {j : ℕ} (hθ : 1 < θ) (hc : 0 < c) (hηc : η * c = θ - 1)
    (hmj : ∀ k, B (k + 1) ≤ θ ^ (j + 1) →
      m k ≤ η * √(θ ^ (j + 1) / log (log (θ ^ (j + 1)))))
    (hj : exp (exp 1) ≤ θ ^ j) (hj1 : 1 ≤ j) :
    P.real {ω | ∃ n, θ ^ j ≤ B n ∧ B n < θ ^ (j + 1) ∧
        c * √(2 * B n * log (log (B n))) ≤ ∑ i ∈ range n, X i ω} ≤
      ((j : ℝ) * log θ) ^ (-(c ^ 2 / θ ^ 2)) := by
  rw [rpow_def_of_pos (mul_pos (by exact_mod_cast hj1) (log_pos hθ)), ← log_pow]
  rw [pow_succ'] at hmj ⊢
  set x := θ ^ j
  have hx0 : 0 < x := (exp_pos _).trans_le hj
  have hlx0 : 0 < log x := (exp_pos 1).trans_le (by rwa [le_log_iff_exp_le hx0])
  have hLx : 1 ≤ log (log x) := by rwa [le_log_iff_exp_le hlx0, le_log_iff_exp_le hx0]
  set y := θ * x with hy
  have hxy : x ≤ y := le_mul_of_one_le_left hx0.le hθ.le
  have hy0 : 0 < y := mul_pos (by linarith) hx0
  have hLxy : log (log x) ≤ log (log y) := log_le_log hlx0 (log_le_log hx0 hxy)
  have hLy0 : 0 < log (log y) := by linarith
  have hη : 0 < η := lt_of_mul_lt_mul_right (by rw [zero_mul, hηc]; linarith) hc.le
  set β := η * √(y / log (log y))
  have hβ : 0 < β := mul_pos hη (sqrt_pos.2 (div_pos hy0 hLy0))
  refine (measureReal_exists_mul_sqrt_two_mul_log_log_le_sum_le h_indep hX hmean hb hB hBtop
    ((one_le_exp (exp_pos 1).le).trans hj) hc.le hβ fun k hk ↦ hmj k hk.le).trans ?_
  set ε := c * √(2 * x * log (log x))
  have hε0 : 0 ≤ ε := mul_nonneg hc.le (sqrt_nonneg _)
  have hε2 : ε ^ 2 = c ^ 2 * (2 * x * log (log x)) := by
    rw [mul_pow, sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hx0.le) (by linarith))]
  -- `β * ε ≤ √2 * (θ - 1) * y`, since `x * log (log x) ≤ y * log (log y)`.
  have hsq : √(y / log (log y)) * √(2 * x * log (log x)) ≤ √2 * y := by
    rw [← sqrt_mul (div_nonneg hy0.le hLy0.le)]
    calc √(y / log (log y) * (2 * x * log (log x)))
        ≤ √(y / log (log y) * (2 * y * log (log y))) :=
          sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg hy0.le hLy0.le))
      _ = √2 * y := by
          rw [show y / log (log y) * (2 * y * log (log y)) = 2 * y ^ 2 by field_simp,
            sqrt_mul zero_le_two, sqrt_sq hy0.le]
  have hβε : β * ε ≤ √2 * (θ - 1) * y := by
    calc β * ε = η * c * (√(y / log (log y)) * √(2 * x * log (log x))) := by ring
      _ ≤ η * c * (√2 * y) := mul_le_mul_of_nonneg_left hsq (by rw [hηc]; linarith)
      _ = √2 * (θ - 1) * y := by rw [hηc]; ring
  have hsqrt2 : √2 / 3 < 1 := by
    rw [div_lt_one three_pos, sqrt_lt' three_pos]
    norm_num
  have hden : 2 * (y + β * ε / 3) ≤ 2 * (θ * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hsqrt2.le (by nlinarith : 0 ≤ (θ - 1) * y)]
  rw [exp_le_exp, neg_div, mul_neg, neg_le_neg_iff]
  calc log (log x) * (c ^ 2 / θ ^ 2) = ε ^ 2 / (2 * (θ * y)) := by
        rw [hε2, hy]
        field_simp
    _ ≤ ε ^ 2 / (2 * (y + β * ε / 3)) := div_le_div_of_nonneg_left (sq_nonneg ε)
        (mul_pos two_pos (by nlinarith [mul_nonneg hβ.le hε0])) hden

/-- **Kolmogorov's upper bound along variance blocks.** Let `X` be an independent family of
square-integrable real random variables with mean `0`, let `B n = ∑ i < n, E[X i ^ 2]` and
suppose `B n → ∞`. Suppose that `X k ≤ m k` almost surely for constants `m k` with
`m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then for every `c > 1`, almost surely
`∑ i < n, X i < c * √(2 * B n * log (log (B n)))` for all large `n`. -/
theorem ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log (h_indep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, X k ω ≤ m k)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0))
    {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∑ i ∈ range n, X i ω < c * √(2 * B n * log (log (B n))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  -- Blocks `θ ^ j ≤ B n < θ ^ (j + 1)` of ratio `θ = (1 + c) / 2 ∈ (1, c)`, summand bounds
  -- `η * √(t / log (log t))` with `η * c = θ - 1`, and the exponent `ρ = c ^ 2 / θ ^ 2 > 1`.
  set θ := (1 + c) / 2 with hθ_def
  have hθ : 1 < θ := by rw [hθ_def]; linarith
  have hθc : θ < c := by rw [hθ_def]; linarith
  have hc0 : 0 < c := by linarith
  set η := (θ - 1) / c
  have hη : 0 < η := div_pos (by linarith) hc0
  have hηc : η * c = θ - 1 := div_mul_cancel₀ _ hc0.ne'
  set ρ := c ^ 2 / θ ^ 2
  have hρ : 1 < ρ := (one_lt_div (pow_pos (by linarith) 2)).2 (by nlinarith [hθc])
  set E : ℕ → Set Ω := fun j ↦ {ω | ∃ n, θ ^ j ≤ B n ∧ B n < θ ^ (j + 1) ∧
    c * √(2 * B n * log (log (B n))) ≤ ∑ i ∈ range n, X i ω}
  have hsum : Summable fun j : ℕ ↦ ((j : ℝ) * log θ) ^ (-ρ) := by
    simp_rw [mul_rpow (Nat.cast_nonneg _) (log_pos hθ).le]
    exact (summable_nat_rpow.2 (by linarith)).mul_right _
  have hθj : Tendsto (fun j : ℕ ↦ θ ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hθ
  have hE : ∀ᶠ j : ℕ in atTop, P.real (E j) ≤ ((j : ℝ) * log θ) ^ (-ρ) := by
    filter_upwards [(hθj.comp (tendsto_add_atTop_nat 1)).eventually
        (TauCeti.eventually_forall_le_mul_sqrt_div_log_log (b := fun k ↦ B (k + 1))
          (hBtop.comp (tendsto_add_atTop_nat 1)) hm hη),
      hθj.eventually_ge_atTop (exp (exp 1)), eventually_ge_atTop 1] with j hmj hj hj1
    simp only [Function.comp_apply] at hmj
    exact measureReal_exists_mul_sqrt_two_mul_log_log_le_sum_le_rpow h_indep hX hmean hb hB hBtop
      hθ hc0 hηc hmj hj hj1
  -- First Borel–Cantelli lemma: almost surely only finitely many blocks fail.
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hsum hE]
    with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
  filter_upwards [hBtop.eventually_ge_atTop (θ ^ J)] with n hn
  obtain ⟨j, hjn, hnj⟩ := exists_nat_pow_near ((one_le_pow₀ hθ.le).trans hn) hθ
  have hJj : J ≤ j := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ hθ).1 (hn.trans_lt hnj))
  exact not_le.1 fun h ↦ hJ j hJj ⟨n, hjn, hnj, h⟩

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}

/-- **The upper half of Kolmogorov's law of the iterated logarithm** (Kolmogorov 1929, §2). Let
`X` be an independent family of square-integrable real random variables with mean `0`, let
`B n = ∑ i < n, E[X i ^ 2]` and suppose `B n → ∞`. Suppose that `X k ≤ m k` almost surely for
constants `m k` with `m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then almost surely the
upper limit of `(∑ i < n, X i) / √(2 * B n * log (log (B n)))`, taken in `EReal`, is at most
`1`. -/
theorem ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one (hindep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, X k ω ≤ m k)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, limsup (fun n ↦
      (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop ≤ 1 := by
  have h := ae_all_iff.2 fun k : ℕ ↦
    hindep.ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log hX hmean hb hB hBtop hm
      (c := 1 + 1 / ((k : ℝ) + 1)) (lt_add_of_pos_right 1 Nat.one_div_pos_of_nat)
  have hpos : ∀ᶠ n in atTop, 0 < √(2 * B n * log (log (B n))) :=
    (TauCeti.tendsto_sqrt_two_mul_log_log_atTop.comp hBtop).eventually_gt_atTop 0
  filter_upwards [h] with ω hω
  have hlim : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 1) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    rw [add_zero] at h0
    simpa only [EReal.coe_one, Function.comp_def] using
      (continuous_coe_real_ereal.tendsto 1).comp h0
  refine ge_of_tendsto' hlim fun k ↦ limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hω k, hpos] with n hn hn0
  exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ hn0).2 hn.le)

/-- **The lower limit in Kolmogorov's law of the iterated logarithm is at least `-1`.** Let `X` be
an independent family of square-integrable real random variables with mean `0`, let
`B n = ∑ i < n, E[X i ^ 2]` and suppose `B n → ∞`. Suppose that `-m k ≤ X k` almost surely for
constants `m k` with `m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then almost surely the
lower limit of `(∑ i < n, X i) / √(2 * B n * log (log (B n)))`, taken in `EReal`, is at least
`-1`. -/
theorem ae_neg_one_le_liminf_sum_div_sqrt_two_mul_variance_log_log (hindep : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 2 P) (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, -m k ≤ X k ω)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, -1 ≤ liminf (fun n ↦
      (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop := by
  have h := ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one (X := -X)
    (hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (fun k ↦ (hX k).neg)
    (fun k ↦ by simpa [integral_neg] using hmean k)
    (fun k ↦ (hb k).mono fun ω hω ↦ by simp only [Pi.neg_apply]; linarith)
    (fun n ↦ by simpa only [Pi.neg_apply, neg_sq] using hB n) hBtop hm
  filter_upwards [h] with ω hω
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div, EReal.coe_neg] at hω
  rw [EReal.neg_le, ← EReal.limsup_neg]
  exact hω

end TauCeti.Probability
