/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LawOfTheIteratedLogarithm.UpperHalf
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Analysis.SpecificLimits.FloorPow
import TauCeti.Probability.Independence.BorelCantelli
import TauCeti.Probability.LawOfTheIteratedLogarithm.BoundedParts
import TauCeti.Probability.Moments.KolmogorovExponential

/-!
# The lower half of the Hartman–Wintner law of the iterated logarithm

Let `X 0, X 1, …` be independent real random variables with mean `0`, let
`S n = ∑ k < n, X k` and `a n = √(2 * n * log (log n))`. This file proves that the upper limit of
`S n / a n` is almost surely at least `σ` when the `X k` are identically distributed with variance
`σ ²`, and, together with the upper half in
`TauCeti.Probability.LawOfTheIteratedLogarithm.UpperHalf`, the Hartman–Wintner law: the upper
and lower limits of `S n / a n` are almost surely `σ` and `-σ`.

*Bounded summands.* Following Kolmogorov, cut the sums at the block ends `n j = ⌊θ ^ j⌋₊`,
`θ > 1`. Suppose that `B n = ∑ k < n, E[X k ^ 2]` satisfies `B n / n → v` and that, for large `n`,
every `|X k|` with `k < n` is at most `η * √(n / log (log n))`. The block sum
`S (n (j + 1)) - S (n j)` then has variance close to `v * (1 - θ⁻¹) * n (j + 1)`, and Kolmogorov's
lower exponential bound (`ProbabilityTheory.iIndepFun.exp_lt_measureReal_sum_gt_of_abs_le`) shows
that it exceeds `c * a (n (j + 1))` with probability at least `1 / log (n (j + 1))`, as soon as
`c ^ 2 * (1 + ε) < v * (1 - θ⁻¹)` and `η` is small compared with `ε`. Since
`log (n (j + 1)) ≤ (j + 1) * log θ`, these probabilities are not summable, and since the block
sums are independent, the second Borel–Cantelli lemma shows that almost surely infinitely many of
these events occur.

*Identically distributed summands.* Truncate `X k` at `η * √(k / log (log k))` and recentre
(`TauCeti.Probability.centeredTruncation`). The truncations satisfy the hypotheses of the first
step with `v = σ ^ 2`, and the partial sums of the remainders are almost surely `o(a n)`
(`TauCeti.Probability.ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log`).
By the upper half applied to `-X`, `S (n j) ≥ -2 * σ * a (n j)` eventually, and
`a (n j) ≤ (3 / 2) * θ^(-1/2) * a (n (j + 1))`, so a block sum exceeding `c * a (n (j + 1))`
forces `S (n (j + 1))` to exceed `(c - O(σ / √θ)) * a (n (j + 1))`. Letting `θ → ∞`, `ε → 0`,
`c → σ` gives the lower half.

Upper and lower limits are taken in `EReal`, where an unbounded sequence has upper limit `⊤`.

## Main results

* `ProbabilityTheory.iIndepFun.ae_frequently_mul_sqrt_two_mul_log_log_lt_sum_sub`: Kolmogorov's
  lower bound along geometric blocks for bounded summands;
* `TauCeti.Probability.ae_le_limsup_sum_div_sqrt_two_mul_log_log_of_identDistrib`: almost surely
  `σ ≤ limsup S n / a n` for independent identically distributed summands;
* `TauCeti.Probability.ae_liminf_sum_div_sqrt_two_mul_log_log_le_neg_of_identDistrib`: almost
  surely `liminf S n / a n ≤ -σ`;
* `TauCeti.Probability.hartman_wintner`: **the Hartman–Wintner law of the iterated logarithm**,
  almost surely `limsup S n / a n = σ` and `liminf S n / a n = -σ`;
* `TauCeti.Probability.ae_limsup_sum_div_sqrt_eq_top_and_liminf_eq_bot_of_identDistrib`: if
  `σ > 0`, then almost surely `limsup S n / √n = ⊤` and `liminf S n / √n = ⊥`, so the scale `√n` of
  the central limit theorem does not bound the paths.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135, §3, pp. 133–135.
* P. Hartman and A. Wintner, *On the law of the iterated logarithm*, American Journal of
  Mathematics 63 (1941).
* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), Theorem 8.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **One block of Kolmogorov's lower bound.** Let `X` be independent with mean `0` and
`|X k| ≤ η * √(N / log (log N))` for `k < N`, and let `B = ∑ k ∈ [m, N), E[X k ^ 2]`. If
`log (log N) > 0`, `c > 0`, `0 < ε ≤ 1`, `c ^ 2 * (1 + ε) * N ≤ B`,
`√2 * c * η * N ≤ (ε / 64) ^ 2 * B` and `256 * B ≤ c ^ 2 * ε ^ 2 * N * log (log N)`, then the
block sum `S N - S m` exceeds `c * √(2 * N * log (log N))` with probability more than
`1 / log N`. -/
private theorem inv_log_lt_measureReal_mul_sqrt_lt_sum_sub (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0) {η c ε : ℝ} {m N : ℕ}
    (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < log (log N))
    (hb : ∀ k < N, ∀ᵐ ω ∂P, |X k ω| ≤ η * √(N / log (log N)))
    (hB : c ^ 2 * (1 + ε) * N ≤ ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P)
    (hBη : √2 * c * η * N ≤ (ε / 64) ^ 2 * ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P)
    (hBl : 256 * ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P ≤ c ^ 2 * ε ^ 2 * N * log (log N)) :
    (log N)⁻¹ < P.real {ω | c * √(2 * N * log (log N)) <
      ∑ k ∈ range N, X k ω - ∑ k ∈ range m, X k ω} := by
  set B := ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P
  set L := log (log (N : ℝ))
  -- `log (log N) > 0` forces `log N > 1`, hence `N > 0`.
  have hln : 1 < log (N : ℝ) := (log_pos_iff (log_natCast_nonneg N)).1 hL
  have hN : 0 < (N : ℝ) := one_pos.trans ((log_pos_iff N.cast_nonneg).1 (one_pos.trans hln))
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  -- The block is nonempty, since its variance is positive.
  have hmN : m ≤ N := by
    by_contra h
    rw [show B = 0 by simp [B, Ico_eq_empty_of_le (not_le.1 h).le]] at hB0
    exact hB0.false
  set x := c * √(2 * N * L)
  have hx : 0 < x := by positivity
  have hx2 : x ^ 2 = c ^ 2 * (2 * N * L) := by rw [mul_pow, sq_sqrt (by positivity)]
  have hxM : x * (η * √(N / L)) = √2 * c * η * N := by
    have hsq : √(2 * N * L) * √(N / L) = √2 * N := by
      rw [← sqrt_mul (by positivity), show 2 * N * L * (N / L) = 2 * (N : ℝ) ^ 2 by
        field_simp, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq hN.le]
    calc x * (η * √(N / L)) = c * η * (√(2 * N * L) * √(N / L)) := by ring
      _ = √2 * c * η * N := by rw [hsq]; ring
  have hkol := h_indep.exp_lt_measureReal_sum_gt_of_abs_le (s := Ico m N) (B := B) (x := x)
    (fun k _ ↦ hX k) (fun k _ ↦ hmean k) (fun k hk ↦ hb k (mem_Ico.1 hk).2) rfl hx hε.le hε1
    (by rw [hxM, div_le_iff₀ hB0]; linarith)
    (by rw [hx2, div_mul_eq_mul_div, le_div_iff₀ hB0]; nlinarith)
  simp_rw [sum_Ico_eq_sub _ hmN] at hkol
  refine lt_of_le_of_lt ?_ hkol
  -- The exponent is at least `-log (log N)`, since `c ^ 2 * (1 + ε) * N ≤ B`.
  rw [show (log N)⁻¹ = exp (-L) by rw [exp_neg, exp_log (by linarith)]]
  refine exp_le_exp.2 ?_
  rw [hx2, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hB hL.le]

/-- **Kolmogorov's lower bound for each geometric block.** Under the hypotheses of
`ProbabilityTheory.iIndepFun.ae_frequently_mul_sqrt_two_mul_log_log_lt_sum_sub` with `c > 0`, for
all large `j` the block sum `∑ k ∈ [⌊θ ^ j⌋₊, N), X k`, `N = ⌊θ ^ (j + 1)⌋₊`, exceeds
`c * √(2 * N * log (log N))` with probability at least `1 / ((j + 1) * log θ)`. -/
private theorem eventually_inv_le_measureReal_mul_sqrt_lt_sum_sub (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0) {v η c θ ε : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, ∫ ω, X k ω ^ 2 ∂P) / n) atTop (𝓝 v))
    (hb : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ᵐ ω ∂P, |X k ω| ≤ η * √(n / log (log n)))
    (hθ : 1 < θ) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcv : c ^ 2 * (1 + ε) < v * (1 - θ⁻¹))
    (hηv : √2 * c * η < (ε / 64) ^ 2 * (v * (1 - θ⁻¹))) :
    ∀ᶠ j : ℕ in atTop, (((j : ℝ) + 1) * log θ)⁻¹ ≤
      P.real {ω | c * √(2 * ⌊θ ^ (j + 1)⌋₊ * log (log ⌊θ ^ (j + 1)⌋₊)) <
        ∑ k ∈ range ⌊θ ^ (j + 1)⌋₊, X k ω - ∑ k ∈ range ⌊θ ^ j⌋₊, X k ω} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hn_le (j : ℕ) : (⌊θ ^ j⌋₊ : ℝ) ≤ θ ^ j := Nat.floor_le (by positivity)
  have hn_mono : Monotone fun j : ℕ ↦ ⌊θ ^ j⌋₊ := fun i j hij ↦
    Nat.floor_le_floor (pow_le_pow_right₀ hθ.le hij)
  have hn_top : Tendsto (fun j : ℕ ↦ ⌊θ ^ j⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hθ)
  have hratio := TauCeti.tendsto_nat_floor_pow_div_nat_floor_pow_succ hθ
  -- From here on, `n j = ⌊θ ^ j⌋₊` is only used through the facts above.
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, n = fun j ↦ ⌊θ ^ j⌋₊ := ⟨_, rfl⟩
  simp only [show ∀ j, ⌊θ ^ j⌋₊ = n j from fun j ↦ by rw [hn]] at hn_le hn_mono hn_top hratio ⊢
  have hn_top' : Tendsto (fun j ↦ n (j + 1)) atTop atTop :=
    hn_top.comp (tendsto_add_atTop_nat 1)
  set V : ℕ → ℝ := fun N ↦ ∑ k ∈ range N, ∫ ω, X k ω ^ 2 ∂P
  set w := v * (1 - θ⁻¹)
  -- The variance `V (n (j + 1)) - V (n j)` of the `j`-th block grows like `w * n (j + 1)`.
  have hblock : Tendsto (fun j ↦ (V (n (j + 1)) - V (n j)) / n (j + 1)) atTop (𝓝 w) := by
    have h := (hv.comp hn_top').sub ((hv.comp hn_top).mul hratio)
    rw [show v - v * θ⁻¹ = w by ring] at h
    refine h.congr' ?_
    filter_upwards [hn_top.eventually_gt_atTop 0] with j hj
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (by exact_mod_cast hj.ne'), sub_div]
  have hηv' : √2 * c * η / (ε / 64) ^ 2 < w := by rwa [div_lt_iff₀' (by positivity)]
  have hloglog : Tendsto (fun j ↦ log (log (n (j + 1) : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop.comp hn_top')
  filter_upwards [hn_top'.eventually hb, hloglog.eventually_gt_atTop 0,
    hloglog.eventually_ge_atTop (256 * (w + 1) / (c ^ 2 * ε ^ 2)),
    hblock.eventually (lt_mem_nhds hcv), hblock.eventually (lt_mem_nhds hηv'),
    hblock.eventually (gt_mem_nhds (lt_add_one w)), hn_top'.eventually_gt_atTop 0]
    with j hbj hL hL' h1 h2 h3 hN
  have hN' : (0 : ℝ) < n (j + 1) := by exact_mod_cast hN
  have hBj : ∑ k ∈ Ico (n j) (n (j + 1)), ∫ ω, X k ω ^ 2 ∂P = V (n (j + 1)) - V (n j) :=
    sum_Ico_eq_sub _ (hn_mono j.le_succ)
  rw [lt_div_iff₀ hN'] at h1
  rw [div_lt_div_iff₀ (by positivity) hN'] at h2
  rw [div_lt_iff₀ hN'] at h3
  rw [div_le_iff₀ (by positivity)] at hL'
  have hlog : log (n (j + 1) : ℝ) ≤ (j + 1) * log θ := by
    rw [← Nat.cast_succ, ← log_pow]
    exact log_le_log hN' (hn_le (j + 1))
  have hlogN : 0 < log (n (j + 1) : ℝ) :=
    one_pos.trans ((log_pos_iff (log_natCast_nonneg _)).1 hL)
  exact (inv_anti₀ hlogN hlog).trans (inv_log_lt_measureReal_mul_sqrt_lt_sum_sub h_indep hX
    hmean hc hε hε1 hL hbj (by rw [hBj]; linarith) (by rw [hBj]; nlinarith)
    (by rw [hBj]; nlinarith)).le

/-- **Kolmogorov's lower bound along geometric blocks.** Let `X` be an independent family of
almost everywhere measurable real random variables with mean `0`, suppose that
`(∑ k < n, E[X k ^ 2]) / n → v` and that for large `n` every `|X k|` with `k < n` is almost surely
at most `η * √(n / log (log n))`. Let `θ > 1` and `0 < ε ≤ 1`, and let `c` satisfy
`c ^ 2 * (1 + ε) < v * (1 - θ⁻¹)` and `√2 * c * η < (ε / 64) ^ 2 * (v * (1 - θ⁻¹))`. Then almost
surely, for infinitely many `j`, the block sum `∑ k ∈ [⌊θ ^ j⌋₊, ⌊θ ^ (j + 1)⌋₊), X k` exceeds
`c * √(2 * N * log (log N))`, where `N = ⌊θ ^ (j + 1)⌋₊`. -/
theorem ae_frequently_mul_sqrt_two_mul_log_log_lt_sum_sub (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0) {v η c θ ε : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, ∫ ω, X k ω ^ 2 ∂P) / n) atTop (𝓝 v))
    (hb : ∀ᶠ n : ℕ in atTop, ∀ k < n, ∀ᵐ ω ∂P, |X k ω| ≤ η * √(n / log (log n)))
    (hθ : 1 < θ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcv : c ^ 2 * (1 + ε) < v * (1 - θ⁻¹))
    (hηv : √2 * c * η < (ε / 64) ^ 2 * (v * (1 - θ⁻¹))) :
    ∀ᵐ ω ∂P, ∃ᶠ j : ℕ in atTop,
      c * √(2 * ⌊θ ^ (j + 1)⌋₊ * log (log ⌊θ ^ (j + 1)⌋₊)) <
        ∑ k ∈ range ⌊θ ^ (j + 1)⌋₊, X k ω - ∑ k ∈ range ⌊θ ^ j⌋₊, X k ω := by
  -- A smaller level only weakens the conclusion, so it suffices to treat `c > 0`.
  wlog hc : 0 < c generalizing c with H
  · have hw : 0 < v * (1 - θ⁻¹) := (by positivity : 0 ≤ c ^ 2 * (1 + ε)).trans_lt hcv
    have h1 : ∀ᶠ c' in 𝓝 (0 : ℝ), c' ^ 2 * (1 + ε) < v * (1 - θ⁻¹) :=
      (by fun_prop : Continuous fun c' : ℝ ↦ c' ^ 2 * (1 + ε)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hw)
    have h2 : ∀ᶠ c' in 𝓝 (0 : ℝ), √2 * c' * η < (ε / 64) ^ 2 * (v * (1 - θ⁻¹)) :=
      (by fun_prop : Continuous fun c' : ℝ ↦ √2 * c' * η).continuousAt.eventually_lt
        continuousAt_const (by simp only [mul_zero, zero_mul]; positivity)
    obtain ⟨c', ⟨hc'1, hc'2⟩, hc'⟩ :=
      ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and eventually_mem_nhdsWithin).exists
        (f := 𝓝[>] (0 : ℝ))
    filter_upwards [H hc'1 hc'2 hc'] with ω hω
    exact hω.mono fun j hj ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith [Set.mem_Ioi.1 hc']) (sqrt_nonneg _)) hj
  have hlogθ : 0 < log θ := log_pos hθ
  have hn_mono : Monotone fun j : ℕ ↦ ⌊θ ^ j⌋₊ := fun i j hij ↦
    Nat.floor_le_floor (pow_le_pow_right₀ hθ.le hij)
  have hprob := eventually_inv_le_measureReal_mul_sqrt_lt_sum_sub h_indep hX hmean hv hb hθ hc hε
    hε1 hcv hηv
  -- From here on, `n j = ⌊θ ^ j⌋₊` is only used through the facts above.
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, n = fun j ↦ ⌊θ ^ j⌋₊ := ⟨_, rfl⟩
  simp only [show ∀ j, ⌊θ ^ j⌋₊ = n j from fun j ↦ by rw [hn]] at hn_mono hprob ⊢
  set x : ℕ → ℝ := fun j ↦ c * √(2 * n (j + 1) * log (log (n (j + 1) : ℝ)))
  -- The probabilities of exceeding `x j` are not summable since `∑ 1 / (j + 1)` diverges: the
  -- second Borel–Cantelli lemma for block sums applies.
  refine h_indep.ae_frequently_sum_sub_mem_of_not_summable hX (S := fun j ↦ range (n j))
    (fun _ _ hij ↦ range_mono (hn_mono hij)) (s := fun j ↦ Set.Ioi (x j))
    (fun _ ↦ measurableSet_Ioi) fun h ↦ ?_
  have hg : Summable fun j : ℕ ↦ (((j : ℝ) + 1) * log θ)⁻¹ := by
    refine h.of_norm_bounded_eventually_nat ?_
    filter_upwards [hprob] with j hj
    rwa [Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
  refine not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
  refine (hg.mul_left (log θ)).congr fun j ↦ ?_
  push_cast
  field_simp

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The deterministic step of the lower half.** Let `a n = √(2 * n * log (log n))`, `σ > 0`,
`0 < q ≤ 1 / 3` and `n j = ⌊(q ^ 2)⁻¹ ^ j⌋₊`. Let `S` and `T` be real sequences such that
`(S n - T n) / √(n * log (log n)) → 0`, `S n > -2 * σ * a n` for all large `n`, and
`T (n (j + 1)) - T (n j) > σ * (1 - 2 * q) * a (n (j + 1))` for infinitely many `j`. Then
`S n / a n ≥ σ * (1 - 7 * q)` for infinitely many `n`. -/
private theorem frequently_mul_le_div_of_frequently_lt_sub {σ q : ℝ} {S T : ℕ → ℝ}
    (hσ : 0 < σ) (hq : 0 < q) (hq3 : q ≤ 1 / 3)
    (hT : ∃ᶠ j : ℕ in atTop, σ * (1 - 2 * q) *
      √(2 * ⌊((q ^ 2)⁻¹) ^ (j + 1)⌋₊ * log (log ⌊((q ^ 2)⁻¹) ^ (j + 1)⌋₊)) <
        T ⌊((q ^ 2)⁻¹) ^ (j + 1)⌋₊ - T ⌊((q ^ 2)⁻¹) ^ j⌋₊)
    (hS : ∀ᶠ n : ℕ in atTop, -(2 * σ) * √(2 * n * log (log n)) < S n)
    (hR : Tendsto (fun n : ℕ ↦ (S n - T n) / √(n * log (log n))) atTop (𝓝 0)) :
    ∃ᶠ n : ℕ in atTop, σ * (1 - 7 * q) ≤ S n / √(2 * n * log (log n)) := by
  have hθ : 1 < (q ^ 2)⁻¹ := one_lt_inv_iff₀.2 ⟨by positivity, by nlinarith⟩
  have hσq : 0 < σ * q := mul_pos hσ hq
  -- For all large `n`: `log (log n) > 0`, the bound on `S n`, and `|S n - T n| < σ * q * a n`.
  have hev : ∀ᶠ n : ℕ in atTop, 0 < log (log (n : ℝ)) ∧
      -(2 * σ) * √(2 * n * log (log n)) < S n ∧
      -(σ * q) * √(2 * n * log (log n)) < S n - T n ∧
      S n - T n < σ * q * √(2 * n * log (log n)) := by
    filter_upwards [hS, hR.eventually (gt_mem_nhds hσq),
      hR.eventually (lt_mem_nhds (neg_lt_zero.2 hσq)),
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0] with n hSn hR1 hR2 hLn
    simp only [Function.comp_apply] at hLn
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hLn)
    have hs : 0 < √(n * log (log n)) := sqrt_pos.2 (mul_pos hn hLn)
    have hsa : √(n * log (log n)) ≤ √(2 * n * log (log n)) := sqrt_le_sqrt (by nlinarith)
    rw [div_lt_iff₀ hs] at hR1
    rw [lt_div_iff₀ hs] at hR2
    refine ⟨hLn, hSn, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hsa hσq.le]
    · nlinarith [mul_le_mul_of_nonneg_left hsa hσq.le]
  have hn_top : Tendsto (fun j : ℕ ↦ ⌊((q ^ 2)⁻¹) ^ j⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hθ)
  have hn_top' : Tendsto (fun j : ℕ ↦ ⌊((q ^ 2)⁻¹) ^ (j + 1)⌋₊) atTop atTop :=
    hn_top.comp (tendsto_add_atTop_nat 1)
  have hratio := TauCeti.tendsto_nat_floor_pow_div_nat_floor_pow_succ hθ
  rw [inv_inv] at hratio
  refine hn_top'.frequently ((hT.and_eventually ((hn_top.eventually hev).and
    ((hn_top'.eventually hev).and (hratio.eventually (gt_mem_nhds
      (by nlinarith : q ^ 2 < (3 / 2 * q) ^ 2)))))).mono fun j hj ↦ ?_)
  -- Along the block from `m = n j` to `N = n (j + 1)`.
  obtain ⟨hTj, ⟨hLm, hSm, -, hRm⟩, ⟨hLN, -, hRN, -⟩, hmN⟩ := hj
  generalize ⌊((q ^ 2)⁻¹) ^ j⌋₊ = m at hTj hLm hSm hRm hmN
  generalize ⌊((q ^ 2)⁻¹) ^ (j + 1)⌋₊ = N at hTj hLN hRN hmN ⊢
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hLN)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hLm)
  rw [div_lt_iff₀ hN0] at hmN
  -- `a m ≤ (3 / 2) * q * a N ≤ a N / 2`.
  have ham := TauCeti.sqrt_two_mul_log_log_le_mul_of_le (by positivity) (by linarith) hm1
    hmN.le
  have haN : 0 < √(2 * N * log (log N)) := by positivity
  have h1 : 2 * σ * √(2 * m * log (log m)) ≤ 3 * (σ * q) * √(2 * N * log (log N)) := by
    nlinarith [mul_le_mul_of_nonneg_left ham (by positivity : (0 : ℝ) ≤ 2 * σ)]
  have h2 : σ * q * √(2 * m * log (log m)) ≤ σ * q * √(2 * N * log (log N)) :=
    mul_le_mul_of_nonneg_left (ham.trans (by nlinarith)) hσq.le
  rw [le_div_iff₀ haN]
  nlinarith

/-- The parameters of the lower half: for `v > 0` and `0 < q ≤ 1 / 3`, the level
`c = √v * (1 - 2 * q)`, the error `ε = q`, a block ratio `θ` with `θ⁻¹ = q ^ 2` and the
truncation parameter `η = q ^ 2 * √v / 2 ^ 15` satisfy the two hypotheses of
`ProbabilityTheory.iIndepFun.ae_frequently_mul_sqrt_two_mul_log_log_lt_sum_sub` for the bound
`2 * η`. -/
private theorem block_parameters {v q θ : ℝ} (hv : 0 < v) (hq : 0 < q) (hq3 : q ≤ 1 / 3)
    (hθ : θ⁻¹ = q ^ 2) :
    (√v * (1 - 2 * q)) ^ 2 * (1 + q) < v * (1 - θ⁻¹) ∧
      √2 * (√v * (1 - 2 * q)) * (2 * (q ^ 2 * √v / 2 ^ 15)) < (q / 64) ^ 2 * (v * (1 - θ⁻¹)) := by
  rw [hθ]
  have hσv : √v ^ 2 = v := sq_sqrt hv.le
  constructor
  · rw [mul_pow, hσv]
    have : 0 < q * (3 - q - 4 * q ^ 2) := mul_pos hq (by nlinarith)
    nlinarith [mul_pos hv this]
  · have hsqrt2 : √2 < 3 / 2 := by
      rw [sqrt_lt' (by norm_num)]
      norm_num
    have hqv : 0 < q ^ 2 * v := by positivity
    have h1 : √2 * (1 - 2 * q) < 4 * (1 - q ^ 2) := by nlinarith [sqrt_nonneg 2]
    rw [show √2 * (√v * (1 - 2 * q)) * (2 * (q ^ 2 * √v / 2 ^ 15)) =
      √2 * (1 - 2 * q) * (q ^ 2 * √v ^ 2) / 16384 by ring, hσv,
      show (q / 64) ^ 2 * (v * (1 - q ^ 2)) = (1 - q ^ 2) * (q ^ 2 * v) / 4096 by ring,
      div_lt_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [mul_lt_mul_of_pos_right h1 hqv]

/-- For independent identically distributed summands with mean `0` and positive second moment
`σ ^ 2` and for `0 < q ≤ 1 / 3`, almost surely `σ * (1 - 7 * q) ≤ S n / √(2 * n * log (log n))`
for infinitely many `n`. The proof applies Kolmogorov's block bound with blocks of ratio `q⁻²`
to the truncations of the `X k`. -/
private theorem ae_frequently_le_sum_div_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) (hσ : 0 < ∫ ω, X 0 ω ^ 2 ∂P)
    {q : ℝ} (hq : 0 < q) (hq3 : q ≤ 1 / 3) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      √(∫ ω, X 0 ω ^ 2 ∂P) * (1 - 7 * q) ≤ (∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set v := ∫ ω, X 0 ω ^ 2 ∂P
  have hσ0 : 0 < √v := sqrt_pos.2 hσ
  -- Blocks of ratio `θ = q⁻²`, error `ε = q`, level `c = σ * (1 - 2 * q)` and truncation
  -- parameter `η`.
  have hθinv : ((q ^ 2)⁻¹)⁻¹ = q ^ 2 := inv_inv _
  have hθ : 1 < (q ^ 2)⁻¹ := one_lt_inv_iff₀.2 ⟨by positivity, by nlinarith⟩
  set η := q ^ 2 * √v / 2 ^ 15
  have hη : 0 < η := by positivity
  obtain ⟨hcv, hηv⟩ := block_parameters hσ hq hq3 hθinv
  -- The truncations `Y k` of the `X k` at the levels `r k`.
  set r : ℕ → ℝ≥0 := fun k ↦ (η * √(k / log (log k))).toNNReal
  have hXk (k : ℕ) : MemLp (X k) 2 P := (hident k).memLp_iff.2 hX
  have hr : Tendsto r atTop atTop := tendsto_real_toNNReal_atTop.comp
    ((tendsto_sqrt_atTop.comp (TauCeti.tendsto_div_log_log_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul_atTop hη)
  have hYv : Tendsto (fun n : ℕ ↦
      (∑ k ∈ range n, ∫ ω, centeredTruncation (X k) P (r k) ω ^ 2 ∂P) / n) atTop (𝓝 v) := by
    have h := tendsto_sum_integral_centeredTruncation_sq_div_of_identDistrib hident hX hr
    rwa [variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable hmean] at h
  -- Kolmogorov's block bound for the truncations.
  have hA := (hindep.centeredTruncation r).ae_frequently_mul_sqrt_two_mul_log_log_lt_sum_sub
    (fun k ↦ ((hXk k).aestronglyMeasurable.centeredTruncation (r k)).aemeasurable)
    (fun k ↦ (hXk k).aestronglyMeasurable.integral_centeredTruncation (r k)) hYv
    ((eventually_forall_lt_abs_centeredTruncation_le (X := X) (P := P) hη.le).mono
      fun n hn k hk ↦ .of_forall (hn k hk)) hθ hq (by linarith) hcv hηv
  -- The remainders `X k - Y k` have partial sums `o(√(n * log (log n)))`, and by the upper half
  -- for `-X`, `S n` is eventually above `-2 * σ * √(2 * n * log (log n))`.
  have hR := ae_tendsto_sum_sub_integral_sub_centeredTruncation_div_sqrt_mul_log_log hident hX hη
  have hint (k : ℕ) : ∫ ω, X k ω ∂P = 0 := (hident k).integral_eq.trans hmean
  have hL := ae_neg_le_liminf_sum_div_sqrt_two_mul_log_log_of_identDistrib hident hX hmean hindep
  filter_upwards [hA, hR, hL] with ω hAω hRω hLω
  simp only [hint, sub_zero, sum_sub_distrib] at hRω
  have hSlow : ((-(2 * √v) : ℝ) : EReal) < liminf (fun n : ℕ ↦
      (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop :=
    have h2 : -(2 * √v) < -√v := by linarith
    (EReal.coe_lt_coe_iff.2 h2).trans_le (by rwa [EReal.coe_neg])
  refine frequently_mul_le_div_of_frequently_lt_sub hσ0 hq hq3 hAω ?_ hRω
  filter_upwards [eventually_lt_of_lt_liminf hSlow,
    TauCeti.tendsto_sqrt_mul_log_log.eventually_gt_atTop 0] with n hn hpos
  have ha : 0 < √(2 * n * log (log n)) :=
    hpos.trans_le (sqrt_le_sqrt (by nlinarith [sqrt_pos.1 hpos]))
  rwa [EReal.coe_lt_coe_iff, lt_div_iff₀ ha] at hn

/-- **The lower half of the Hartman–Wintner law of the iterated logarithm.** Let `X 0, X 1, …`
be independent and identically distributed with `E[X 0] = 0` and `E[X 0 ^ 2] = σ ^ 2 < ∞`. Then
almost surely the upper limit of `(∑ k < n, X k) / √(2 * n * log (log n))`, taken in `EReal`, is
at least `σ`. -/
theorem ae_le_limsup_sum_div_sqrt_two_mul_log_log_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, (√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) ≤ limsup (fun n : ℕ ↦
      (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop := by
  rcases (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (X 0 ω)).eq_or_lt with h0 | hpos
  · -- If `σ = 0`, the bound `-σ ≤ liminf` already gives `0 ≤ limsup`.
    filter_upwards [ae_neg_le_liminf_sum_div_sqrt_two_mul_log_log_of_identDistrib hident hX hmean
      hindep] with ω hω
    rw [← h0, sqrt_zero, EReal.coe_zero, neg_zero] at hω
    rw [← h0, sqrt_zero, EReal.coe_zero]
    exact hω.trans liminf_le_limsup
  set σ := √(∫ ω, X 0 ω ^ 2 ∂P)
  -- If `σ > 0`, the bounds `σ * (1 - 7 * q)` for `q = 1 / (m + 3)` tend to `σ`.
  have h := ae_all_iff.2 fun m : ℕ ↦ ae_frequently_le_sum_div_of_identDistrib hident hX hmean
    hindep hpos (q := ((m : ℝ) + 3)⁻¹) (by positivity)
    (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [m.cast_nonneg (α := ℝ)]))
  filter_upwards [h] with ω hω
  have hlim : Tendsto (fun m : ℕ ↦ ((σ * (1 - 7 * ((m : ℝ) + 3)⁻¹) : ℝ) : EReal)) atTop
      (𝓝 (σ : EReal)) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 3
        tendsto_natCast_atTop_atTop)
    have h1 := (h0.const_mul 7).const_sub 1 |>.const_mul σ
    rw [mul_zero, sub_zero, mul_one] at h1
    exact (continuous_coe_real_ereal.tendsto σ).comp h1
  exact le_of_tendsto' hlim fun m ↦ le_limsup_of_frequently_le
    ((hω m).mono fun n hn ↦ EReal.coe_le_coe_iff.2 hn)

/-- **The lower limit in the Hartman–Wintner law is at most `-σ`.** Let `X 0, X 1, …` be
independent and identically distributed with `E[X 0] = 0` and `E[X 0 ^ 2] = σ ^ 2 < ∞`. Then
almost surely the lower limit of
`(∑ k < n, X k) / √(2 * n * log (log n))`, taken in `EReal`, is at most `-σ`. -/
theorem ae_liminf_sum_div_sqrt_two_mul_log_log_le_neg_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, liminf (fun n : ℕ ↦
      (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal)) atTop ≤
        -(√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) := by
  have h := ae_le_limsup_sum_div_sqrt_two_mul_log_log_of_identDistrib (X := -X)
    (fun k ↦ (hident k).comp measurable_neg) hX.neg (by simpa [integral_neg] using hmean)
    (hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
  filter_upwards [h] with ω hω
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div, EReal.coe_neg, neg_sq] at hω
  rw [EReal.le_neg, ← EReal.limsup_neg]
  exact hω

/-- **The Hartman–Wintner law of the iterated logarithm** (Hartman and Wintner, 1941; Durrett,
Theorem 8.5.2). Let `X 0, X 1, …` be independent and identically distributed with `E[X 0] = 0`
and `E[X 0 ^ 2] = σ ^ 2 < ∞`. Then almost surely the upper limit of
`(∑ k < n, X k) / √(2 * n * log (log n))` is `σ` and its lower limit is `-σ`, both taken in
`EReal`. -/
theorem hartman_wintner (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P,
      limsup (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal))
          atTop = (√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) ∧
        liminf (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √(2 * n * log (log n)) : ℝ) : EReal))
          atTop = -(√(∫ ω, X 0 ω ^ 2 ∂P) : EReal) := by
  filter_upwards [ae_limsup_sum_div_sqrt_two_mul_log_log_le_of_identDistrib hident hX hmean hindep,
    ae_le_limsup_sum_div_sqrt_two_mul_log_log_of_identDistrib hident hX hmean hindep,
    ae_neg_le_liminf_sum_div_sqrt_two_mul_log_log_of_identDistrib hident hX hmean hindep,
    ae_liminf_sum_div_sqrt_two_mul_log_log_le_neg_of_identDistrib hident hX hmean hindep]
    with ω h₁ h₂ h₃ h₄
  exact ⟨le_antisymm h₁ h₂, le_antisymm h₄ h₃⟩

/-- A real sequence whose upper limit on the scale `√(2 * n * log (log n))` is positive has upper
limit `⊤` on the smaller scale `√n`. -/
private theorem limsup_div_sqrt_eq_top_of_pos {S : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hS : (σ : EReal) ≤
      limsup (fun n : ℕ ↦ ((S n / √(2 * n * log (log n)) : ℝ) : EReal)) atTop) :
    limsup (fun n : ℕ ↦ ((S n / √n : ℝ) : EReal)) atTop = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro C
  have hσ2 : ((σ / 2 : ℝ) : EReal) < σ := EReal.coe_lt_coe_iff.2 (half_lt_self hσ)
  have hlog : Tendsto (fun n : ℕ ↦ log (log (n : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  -- `S n / √n = S n / √(2 * n * log (log n)) * √(2 * log (log n))`, and the last factor diverges.
  have hfac : Tendsto (fun n : ℕ ↦ σ / 2 * √(2 * log (log (n : ℝ)))) atTop atTop :=
    (tendsto_sqrt_atTop.comp (hlog.const_mul_atTop two_pos)).const_mul_atTop (half_pos hσ)
  refine (EReal.coe_lt_coe_iff.2 (lt_add_one C)).trans_le (le_limsup_of_frequently_le
    (((frequently_lt_of_lt_limsup (by isBoundedDefault) (hσ2.trans_le hS)).and_eventually
      ((hfac.eventually_ge_atTop (C + 1)).and (hlog.eventually_gt_atTop 0))).mono ?_))
  rintro n ⟨hn, hC, hL⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hL)
  rw [EReal.coe_lt_coe_iff] at hn
  refine EReal.coe_le_coe_iff.2 (hC.trans ((mul_le_mul_of_nonneg_right hn.le
    (sqrt_nonneg _)).trans_eq ?_))
  rw [show 2 * (n : ℝ) * log (log n) = n * (2 * log (log n)) by ring, sqrt_mul hn0.le,
    ← div_div, div_mul_cancel₀ _ (by positivity)]

/-- **Partial sums are unbounded on the scale of the central limit theorem.** Let `X 0, X 1, …` be
independent and identically distributed with `E[X 0] = 0` and `0 < E[X 0 ^ 2] < ∞`. Then almost
surely the upper limit of `(∑ k < n, X k) / √n` is `⊤` and its lower limit is `⊥`, both taken in
`EReal`, although these quotients converge in distribution. -/
theorem ae_limsup_sum_div_sqrt_eq_top_and_liminf_eq_bot_of_identDistrib
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hindep : iIndepFun X P) (hσ : 0 < ∫ ω, X 0 ω ^ 2 ∂P) :
    ∀ᵐ ω ∂P,
      limsup (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √n : ℝ) : EReal)) atTop = ⊤ ∧
        liminf (fun n : ℕ ↦ (((∑ k ∈ range n, X k ω) / √n : ℝ) : EReal)) atTop = ⊥ := by
  filter_upwards [hartman_wintner hident hX hmean hindep] with ω ⟨hsup, hinf⟩
  refine ⟨limsup_div_sqrt_eq_top_of_pos (sqrt_pos.2 hσ) hsup.ge, ?_⟩
  -- The lower limit is minus the upper limit for `-S`.
  have h := limsup_div_sqrt_eq_top_of_pos (S := fun n ↦ -∑ k ∈ range n, X k ω) (sqrt_pos.2 hσ) (by
    simp only [neg_div, EReal.coe_neg]
    rw [← Pi.neg_def, EReal.limsup_neg, hinf, neg_neg])
  simp only [neg_div, EReal.coe_neg] at h
  rwa [← Pi.neg_def, EReal.limsup_neg, EReal.neg_eq_top_iff] at h

end TauCeti.Probability
