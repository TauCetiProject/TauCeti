/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Bernstein.Maximal
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Log.LogLog
import TauCeti.Analysis.SpecificLimits.GeometricSubsequence
import TauCeti.Probability.Independence.BorelCantelli
import TauCeti.Probability.LawOfTheIteratedLogarithm.UpperHalf
import TauCeti.Probability.LawOfTheIteratedLogarithm.VarianceClock
import TauCeti.Probability.Moments.KolmogorovExponential

/-!
# Kolmogorov's law of the iterated logarithm

Let `X 0, X 1, …` be independent real random variables with mean `0`, let
`S n = ∑ i < n, X i` and let `B n = ∑ i < n, E[X i ^ 2]` be the variance of `S n`. Kolmogorov's
law of the iterated logarithm says that if `B n → ∞` and `|X n| ≤ m n` for constants with
`m n = o(√(B (n + 1) / log (log (B (n + 1)))))`, then almost surely the upper and lower limits
of `S n / √(2 * B n * log (log (B n)))` are `1` and `-1`.

*Upper half* (Kolmogorov, §2): `limsup ≤ 1` and `-1 ≤ liminf`; the first needs only the upper
bounds `X n ≤ m n`, the second only the lower bounds `-m n ≤ X n`. It is the case `v = 1` of
`ProbabilityTheory.iIndepFun.ae_eventually_sum_lt_mul_sqrt_two_mul_log_log`, the upper bound
along a monotone clock `B` with `∑ i < n, E[X i ^ 2] ≤ v * B n`, here the variance itself. The
condition on `m` makes the summands `X i`, `i < n`, at most `η * √(B n / log (log (B n)))` for
large `n`, with `η` as small as we like (`TauCeti.eventually_forall_le_mul_sqrt_div_log_log`), so
every `c > 1` is admissible.

*Lower half* (Kolmogorov, §3): `1 ≤ limsup` and `liminf ≤ -1`. Cut the sums at indices `n j`
whose variances `B (n j)` grow geometrically with ratio `θ > 1`
(`TauCeti.Probability.exists_monotone_tendsto_sum_integral_sq_div_pow_of_ae_abs_le`). The block
sum `S (n (j + 1)) - S (n j)` has variance asymptotic to `(1 - θ⁻¹) * T`, `T = B (n (j + 1))`,
and Kolmogorov's lower exponential bound
(`ProbabilityTheory.iIndepFun.inv_log_lt_measureReal_mul_sqrt_lt_sum_sub`) shows that it exceeds
`c * √(2 * T * log (log T))` with probability at least `1 / log T ≥ 1 / ((j + 2) * log θ)` when
`c ^ 2 < 1 - θ⁻¹`. These probabilities are not summable and the block sums are independent, so by
the second Borel–Cantelli lemma infinitely many of these events occur. By the upper half for
`-X`, `S (n j) > -2 * √(2 * B (n j) * log (log (B (n j))))` eventually, which is small against
`√(2 * T * log (log T))` for large `θ`. Letting `θ → ∞` and `c → 1` gives `1 ≤ limsup`.

Upper and lower limits are taken in `EReal`, where an unbounded sequence has upper limit `⊤`.

## Main results

* `ProbabilityTheory.iIndepFun.ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log`: for every
  `c > 1`, almost surely `S n < c * √(2 * B n * log (log (B n)))` for all large `n`;
* `ProbabilityTheory.iIndepFun.ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one`: almost
  surely the upper limit of `S n / √(2 * B n * log (log (B n)))` is at most `1`;
* `ProbabilityTheory.iIndepFun.ae_neg_one_le_liminf_sum_div_sqrt_two_mul_variance_log_log`:
  almost surely its lower limit is at least `-1`;
* `ProbabilityTheory.iIndepFun.inv_log_lt_measureReal_mul_sqrt_lt_sum_sub`: Kolmogorov's lower
  bound for one block, along an arbitrary clock `t`, here the accumulated variance and in the
  Hartman–Wintner law `t = n`;
* `ProbabilityTheory.iIndepFun.ae_frequently_mul_sqrt_two_mul_variance_log_log_lt_sum_sub`:
  Kolmogorov's lower bound along geometric variance blocks;
* `ProbabilityTheory.iIndepFun.ae_one_le_limsup_sum_div_sqrt_two_mul_variance_log_log` and
  `ProbabilityTheory.iIndepFun.ae_liminf_sum_div_sqrt_two_mul_variance_log_log_le_neg_one`:
  almost surely the upper limit is at least `1` and the lower limit at most `-1`;
* `ProbabilityTheory.iIndepFun.kolmogorov_lil`: **Kolmogorov's law of the iterated logarithm**,
  almost surely the upper limit is `1` and the lower limit is `-1`.

## References

* A. Kolmogoroff, *Über das Gesetz des iterierten Logarithmus*, Mathematische Annalen 101 (1929),
  126–135: conditions I and II on p. 126, the upper half in §2, pp. 132–133, and the lower half
  in §3, pp. 133–135.
-/
public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {m B : ℕ → ℝ}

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
  have hc0 : 0 < c := by linarith
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n ↦ by
    rw [hB, hB, sum_range_succ]
    exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)
  -- Summand bounds `η * √(B n / log (log (B n)))` with `η * c = c ^ 2 - 1`.
  set η := (c ^ 2 - 1) / c
  have hc2 : 0 < c ^ 2 - 1 := by nlinarith
  have hη : 0 < η := div_pos hc2 hc0
  have hηc : η * c = c ^ 2 - 1 := div_mul_cancel₀ _ hc0.ne'
  have hsqrt2 : √2 / 3 < 1 := by
    rw [div_lt_one three_pos, sqrt_lt' three_pos]
    norm_num
  refine h_indep.ae_eventually_sum_lt_mul_sqrt_two_mul_log_log hX hmean hBmono hBtop (v := 1)
    (η := η) (fun n ↦ (hB n).symm.le.trans_eq (one_mul _).symm) ?_ hc0 ?_
  · filter_upwards [hBtop.eventually (TauCeti.eventually_forall_le_mul_sqrt_div_log_log
      (b := fun k ↦ B (k + 1)) (hBtop.comp (tendsto_add_atTop_nat 1)) hm hη)] with n hn k hk
    exact (hb k).mono fun ω hω ↦ hω.trans (hn k (hBmono (by omega)))
  · rw [mul_assoc, hηc]
    nlinarith [mul_lt_mul_of_pos_right hsqrt2 hc2]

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

/-- **One block of Kolmogorov's lower bound.** Let `X` be independent with mean `0`, let `t` be a
clock with `log (log t) > 0` and `|X k| ≤ η * √(t / log (log t))` for `k < N`, and let
`B = ∑ k ∈ [m, N), E[X k ^ 2]`. If `c > 0`, `0 < ε ≤ 1`, `c ^ 2 * (1 + ε) * t ≤ B`,
`√2 * c * η * t ≤ (ε / 64) ^ 2 * B` and `256 * B ≤ c ^ 2 * ε ^ 2 * t * log (log t)`, then the
block sum `S N - S m` exceeds `c * √(2 * t * log (log t))` with probability more than
`1 / log t`. The Hartman–Wintner law uses the clock `t = N`, and Kolmogorov's law the accumulated
variance `t = ∑ k < N, E[X k ^ 2]`. -/
theorem inv_log_lt_measureReal_mul_sqrt_lt_sum_sub (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0) {η c ε t : ℝ} {m N : ℕ}
    (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < log (log t))
    (hb : ∀ k < N, ∀ᵐ ω ∂P, |X k ω| ≤ η * √(t / log (log t)))
    (hB : c ^ 2 * (1 + ε) * t ≤ ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P)
    (hBη : √2 * c * η * t ≤ (ε / 64) ^ 2 * ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P)
    (hBl : 256 * ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P ≤ c ^ 2 * ε ^ 2 * t * log (log t)) :
    (log t)⁻¹ < P.real {ω | c * √(2 * t * log (log t)) <
      ∑ k ∈ range N, X k ω - ∑ k ∈ range m, X k ω} := by
  set B := ∑ k ∈ Ico m N, ∫ ω, X k ω ^ 2 ∂P
  set L := log (log t)
  -- The clock is positive: `t ≠ 0` since `log (log 0) = 0`, and `t < 0` would make
  -- `256 * B` negative.
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp [L] at hL
  have ht : 0 < t := by
    refine (lt_or_gt_of_ne ht0).resolve_left fun h ↦ ?_
    have hB0 : 0 ≤ B := sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
    nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < c ^ 2 * ε ^ 2 * L) h]
  -- If `log t < 0` the claim is trivial; otherwise `log (log t) > 0` forces `log t > 1`.
  rcases lt_or_ge (log t) 0 with hlt | hlt
  · exact (inv_lt_zero.2 hlt).trans_le measureReal_nonneg
  have hln : 1 < log t := (log_pos_iff hlt).1 hL
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  -- The block is nonempty, since its variance is positive.
  have hmN : m ≤ N := by
    by_contra h
    rw [show B = 0 by simp [B, Ico_eq_empty_of_le (not_le.1 h).le]] at hB0
    exact hB0.false
  set x := c * √(2 * t * L)
  have hx : 0 < x := by positivity
  have hx2 : x ^ 2 = c ^ 2 * (2 * t * L) := by rw [mul_pow, sq_sqrt (by positivity)]
  have hxM : x * (η * √(t / L)) = √2 * c * η * t := by
    have hsq : √(2 * t * L) * √(t / L) = √2 * t := by
      rw [← sqrt_mul (by positivity), show 2 * t * L * (t / L) = 2 * t ^ 2 by
        field_simp, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq ht.le]
    calc x * (η * √(t / L)) = c * η * (√(2 * t * L) * √(t / L)) := by ring
      _ = √2 * c * η * t := by rw [hsq]; ring
  have hkol := h_indep.exp_lt_measureReal_sum_gt_of_abs_le (s := Ico m N) (B := B) (x := x)
    (fun k _ ↦ hX k) (fun k _ ↦ hmean k) (fun k hk ↦ hb k (mem_Ico.1 hk).2) rfl hx hε.le hε1
    (by rw [hxM, div_le_iff₀ hB0]; linarith)
    (by rw [hx2, div_mul_eq_mul_div, le_div_iff₀ hB0]; nlinarith)
  simp_rw [sum_Ico_eq_sub _ hmN] at hkol
  refine lt_of_le_of_lt ?_ hkol
  -- The exponent is at least `-log (log t)`, since `c ^ 2 * (1 + ε) * t ≤ B`.
  rw [show (log t)⁻¹ = exp (-L) by rw [exp_neg, exp_log (by linarith)]]
  refine exp_le_exp.2 ?_
  rw [hx2, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hB hL.le]

/-- The parameters of Kolmogorov's block bound: if `0 < c` and `c ^ 2 < w`, there are an error
`0 < ε ≤ 1` with `c ^ 2 * (1 + ε) < w` and a size `η > 0` of the summand bounds with
`√2 * c * η ≤ (ε / 64) ^ 2 * (w / 2)`. -/
private theorem exists_block_parameters {c w : ℝ} (hc : 0 < c) (hcw : c ^ 2 < w) :
    ∃ ε η : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ c ^ 2 * (1 + ε) < w ∧
      √2 * c * η ≤ (ε / 64) ^ 2 * (w / 2) := by
  have hw : 0 < w := (sq_nonneg c).trans_lt hcw
  set ε := min 1 ((w - c ^ 2) / (2 * c ^ 2))
  have hε : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  refine ⟨ε, (ε / 64) ^ 2 * w / (4 * c), hε, min_le_left _ _, by positivity, ?_, ?_⟩
  · have : c ^ 2 * ε ≤ (w - c ^ 2) / 2 :=
      calc c ^ 2 * ε ≤ c ^ 2 * ((w - c ^ 2) / (2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (w - c ^ 2) / 2 := by field_simp
    nlinarith
  · have hsqrt2 : √2 ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc √2 * c * ((ε / 64) ^ 2 * w / (4 * c)) ≤ 2 * c * ((ε / 64) ^ 2 * w / (4 * c)) := by
          gcongr
      _ = (ε / 64) ^ 2 * (w / 2) := by field_simp; ring

/-- **Kolmogorov's lower bound for each variance block.** Under the hypotheses of
`ProbabilityTheory.iIndepFun.ae_frequently_mul_sqrt_two_mul_variance_log_log_lt_sum_sub` with
`c > 0`, and the consequences `θ > 1`, `B` monotone, `B → ∞` and `B (n j) → ∞` proved there, for
all large `j` the block sum `∑ i ∈ [n j, n (j + 1)), X i` exceeds
`c * √(2 * T * log (log T))`, `T = B (n (j + 1))`, with probability at least
`1 / ((j + 2) * log θ)`. -/
private theorem eventually_inv_le_measureReal_mul_sqrt_two_mul_variance_log_log_lt_sum_sub
    (h_indep : iIndepFun X P) (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0)
    (hb : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ m k) (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0))
    (hBmono : Monotone B) (hBtop : Tendsto B atTop atTop)
    {θ c : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hcθ : c ^ 2 < 1 - θ⁻¹) {n : ℕ → ℕ} (hn : Monotone n)
    (hnB : Tendsto (fun j ↦ B (n j) / θ ^ j) atTop (𝓝 1))
    (hBn : Tendsto (fun j ↦ B (n j)) atTop atTop) :
    ∀ᶠ j : ℕ in atTop, (((j : ℝ) + 2) * log θ)⁻¹ ≤
      P.real {ω | c * √(2 * B (n (j + 1)) * log (log (B (n (j + 1))))) <
        ∑ i ∈ range (n (j + 1)), X i ω - ∑ i ∈ range (n j), X i ω} := by
  set w := 1 - θ⁻¹
  have hw : 0 < w := (sq_nonneg c).trans_lt hcθ
  set T : ℕ → ℝ := fun j ↦ B (n (j + 1))
  have hT : Tendsto T atTop atTop := hBn.comp (tendsto_add_atTop_nat 1)
  -- The variance `T j - B (n j)` of the `j`-th block is asymptotic to `w * T j`.
  have hblock : Tendsto (fun j ↦ (T j - B (n j)) / T j) atTop (𝓝 w) := by
    refine (tendsto_const_nhds.sub (TauCeti.tendsto_div_succ_of_tendsto_div_pow hnB)).congr' ?_
    filter_upwards [hT.eventually_gt_atTop 0] with j hj
    rw [sub_div, div_self hj.ne']
  -- The error `ε` of Kolmogorov's bound and the size `η` of the summand bounds.
  obtain ⟨ε, η, hε, hε1, hη, hcε, hηc⟩ := exists_block_parameters hc hcθ
  -- For large `j`, the summands of the first `n (j + 1)` indices are at most
  -- `η * √(T j / log (log (T j)))`.
  have hbound := hT.eventually (TauCeti.eventually_forall_le_mul_sqrt_div_log_log
    (b := fun k ↦ B (k + 1)) (hBtop.comp (tendsto_add_atTop_nat 1)) hm hη)
  have hloglog : Tendsto (fun j ↦ log (log (T j))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp hT
  have hTθ : Tendsto (fun j ↦ T j / θ ^ (j + 1)) atTop (𝓝 1) :=
    hnB.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hbound, hloglog.eventually_gt_atTop 0,
    hloglog.eventually_ge_atTop (256 / (c ^ 2 * ε ^ 2)), hblock.eventually (lt_mem_nhds hcε),
    hblock.eventually (lt_mem_nhds (half_lt_self hw)), hTθ.eventually (gt_mem_nhds hθ),
    hT.eventually_gt_atTop 1] with j hbj hL hL' h1 h2 h3 hT1
  have hT0 : 0 < T j := one_pos.trans hT1
  have hBj : ∑ k ∈ Ico (n j) (n (j + 1)), ∫ ω, X k ω ^ 2 ∂P = T j - B (n j) := by
    rw [sum_Ico_eq_sub _ (hn j.le_succ), ← hB, ← hB]
  have hBnj : 0 ≤ B (n j) := (hB _).symm ▸ sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  rw [lt_div_iff₀ hT0] at h1 h2
  rw [div_lt_iff₀ (by positivity)] at h3
  rw [div_le_iff₀ (by positivity)] at hL'
  -- `log (T j) ≤ (j + 2) * log θ`, since `T j < θ ^ (j + 2)`.
  have hlog : log (T j) ≤ ((j : ℝ) + 2) * log θ := by
    rw [show ((j : ℝ) + 2) = ((j + 2 : ℕ) : ℝ) by push_cast; ring, ← log_pow]
    exact log_le_log hT0 (by rw [pow_succ θ (j + 1)]; linarith)
  refine (inv_anti₀ (log_pos hT1) hlog).trans
    (inv_log_lt_measureReal_mul_sqrt_lt_sum_sub h_indep hX hmean hc hε hε1 hL
      (fun k hk ↦ (hb k).mono fun ω hω ↦ hω.trans (hbj k (hBmono (Nat.succ_le_of_lt hk))))
      ?_ ?_ ?_).le
  · rw [hBj]
    linarith
  · rw [hBj]
    nlinarith [mul_le_mul_of_nonneg_right hηc hT0.le,
      mul_le_mul_of_nonneg_left h2.le (sq_nonneg (ε / 64))]
  · rw [hBj]
    nlinarith [mul_le_mul_of_nonneg_left hL' hT0.le]

/-- **Kolmogorov's lower bound along variance blocks** (Kolmogorov 1929, §3). Let `X` be an
independent family of almost everywhere measurable real random variables with mean `0` and let
`B n = ∑ i < n, E[X i ^ 2]`. Suppose that `|X k| ≤ m k` almost surely for constants `m k` with
`m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Let `n` be monotone indices with
`B (n j) / θ ^ j → 1` and let `c ^ 2 < 1 - θ⁻¹`; these two hypotheses force `θ > 1`. Then almost
surely, for infinitely many `j`, the block sum `∑ i ∈ [n j, n (j + 1)), X i` exceeds
`c * √(2 * T * log (log T))`, where `T = B (n (j + 1))`. -/
theorem ae_frequently_mul_sqrt_two_mul_variance_log_log_lt_sum_sub (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0)
    (hb : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ m k) (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0))
    {θ c : ℝ} (hcθ : c ^ 2 < 1 - θ⁻¹) {n : ℕ → ℕ} (hn : Monotone n)
    (hnB : Tendsto (fun j ↦ B (n j) / θ ^ j) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, c * √(2 * B (n (j + 1)) * log (log (B (n (j + 1))))) <
      ∑ i ∈ range (n (j + 1)), X i ω - ∑ i ∈ range (n j), X i ω := by
  have hw : 0 < 1 - θ⁻¹ := (sq_nonneg c).trans_lt hcθ
  -- A smaller level only weakens the conclusion, so it suffices to treat `c > 0`.
  wlog hc : 0 < c generalizing c with H
  · have hc' : 0 < √((1 - θ⁻¹) / 2) := sqrt_pos.2 (by positivity)
    filter_upwards [H (c := √((1 - θ⁻¹) / 2)) (by rw [sq_sqrt (by positivity)]; linarith) hc']
      with ω hω
    exact hω.mono fun j hj ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)) hj
  -- `θ > 1`: `θ⁻¹ < 1`, and `θ ≤ 0` is impossible since then `B (n j) / θ ^ j ≤ 0` for odd `j`.
  have hθ : 1 < θ := by
    rcases le_or_gt θ 0 with h0 | h0
    · obtain ⟨J, hJ⟩ := eventually_atTop.1 (hnB.eventually (lt_mem_nhds one_pos))
      refine absurd (hJ (2 * J + 1) (by omega)) (not_lt.2 (div_nonpos_of_nonneg_of_nonpos ?_
        ((Odd.pow_nonpos_iff ⟨J, rfl⟩).2 h0)))
      exact (hB _).symm ▸ sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
    · exact (inv_lt_one₀ h0).1 (by linarith)
  have hlogθ : 0 < log θ := log_pos hθ
  -- `B` is monotone, and `B (n j) → ∞`, hence `B → ∞`.
  have hBmono : Monotone B := monotone_nat_of_le_succ fun n ↦ by
    rw [hB, hB, sum_range_succ]
    exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)
  have hBn : Tendsto (fun j ↦ B (n j)) atTop atTop :=
    (hnB.pos_mul_atTop one_pos (tendsto_pow_atTop_atTop_of_one_lt hθ)).congr fun j ↦
      div_mul_cancel₀ _ (pow_pos (by linarith) j).ne'
  have hBtop : Tendsto B atTop atTop := tendsto_atTop_atTop_of_monotone hBmono fun b ↦
    let ⟨j, hj⟩ := (hBn.eventually_ge_atTop b).exists
    ⟨n j, hj⟩
  have hprob := eventually_inv_le_measureReal_mul_sqrt_two_mul_variance_log_log_lt_sum_sub
    h_indep hX hmean hb hB hm hBmono hBtop hθ hc hcθ hn hnB hBn
  -- The probabilities are not summable since `∑ 1 / (j + 2)` diverges: the second
  -- Borel–Cantelli lemma for block sums applies.
  exact h_indep.ae_frequently_sum_sub_mem_of_inv_le_measureReal hX (S := fun j ↦ range (n j))
    (fun _ _ hij ↦ range_mono (hn hij))
    (s := fun j ↦ Set.Ioi (c * √(2 * B (n (j + 1)) * log (log (B (n (j + 1)))))))
    (fun _ ↦ measurableSet_Ioi) hlogθ 2 (by simpa only [Nat.cast_ofNat, Set.mem_Ioi] using hprob)

/-- Under the hypotheses of Kolmogorov's law, for every `k : ℕ`, almost surely
`1 - 5 * q ≤ S n / √(2 * B n * log (log (B n)))`, `q = 1 / (k + 3)`, for infinitely many `n`.
The proof applies Kolmogorov's block bound with blocks of variance ratio `q⁻²` and level
`1 - 2 * q`, and the upper half for `-X` to the partial sum before each block. -/
private theorem ae_frequently_le_sum_div_sqrt_two_mul_variance_log_log (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0)
    (hb : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ m k) (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P)
    (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) (k : ℕ) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop,
      1 - 5 * ((k : ℝ) + 3)⁻¹ ≤ (∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set q := ((k : ℝ) + 3)⁻¹
  have hq : 0 < q := by positivity
  have hq3 : q ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
  have hθ : 1 < (q ^ 2)⁻¹ := one_lt_inv_iff₀.2 ⟨by positivity, by nlinarith⟩
  have hBtop' : Tendsto (fun k ↦ B (k + 1)) atTop atTop := hBtop.comp (tendsto_add_atTop_nat 1)
  -- The summand bounds are also `o(√(B (k + 1)))`.
  have hm' := TauCeti.tendsto_div_sqrt_of_tendsto_div_sqrt_div_log_log hBtop' hm
  -- Blocks whose accumulated variances grow geometrically with ratio `q⁻²`.
  obtain ⟨n, hn, hntop, hnB, -, -⟩ :=
    TauCeti.Probability.exists_monotone_tendsto_sum_integral_sq_div_pow_of_ae_abs_le
      (.of_forall hb) (by simpa only [← hB] using hBtop) (by simpa only [← hB] using hm') hθ
  simp only [← hB] at hnB
  have hA := h_indep.ae_frequently_mul_sqrt_two_mul_variance_log_log_lt_sum_sub hX hmean hb hB hm
    (c := 1 - 2 * q) (by rw [inv_inv]; nlinarith) hn hnB
  -- By the upper half for `-X`, eventually `-S n < 2 * √(2 * B n * log (log (B n)))`.
  have hU := ae_eventually_sum_lt_mul_sqrt_two_mul_variance_log_log (X := -X) (m := m)
    (h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
    (fun k ↦ (MemLp.of_bound (hX k).aestronglyMeasurable (m k)
      ((hb k).mono fun ω hω ↦ by rwa [Real.norm_eq_abs])).neg)
    (fun k ↦ by simpa [integral_neg] using hmean k)
    (fun k ↦ (hb k).mono fun ω hω ↦ (neg_le_abs _).trans hω)
    (fun n ↦ by simpa only [Pi.neg_apply, neg_sq] using hB n) hBtop hm one_lt_two
  have hBn : Tendsto (fun j ↦ B (n j)) atTop atTop := hBtop.comp hntop
  have hT : Tendsto (fun j ↦ B (n (j + 1))) atTop atTop := hBn.comp (tendsto_add_atTop_nat 1)
  have hratio := TauCeti.tendsto_div_succ_of_tendsto_div_pow hnB
  rw [inv_inv] at hratio
  filter_upwards [hA, hU] with ω hAω hUω
  simp only [Pi.neg_apply, sum_neg_distrib] at hUω
  refine (hntop.comp (tendsto_add_atTop_nat 1)).frequently ((hAω.and_eventually
    ((hntop.eventually hUω).and ((hBn.eventually_ge_atTop 1).and
      ((hT.eventually_gt_atTop 0).and ((hratio.eventually (gt_mem_nhds
        (by nlinarith : q ^ 2 < (3 / 2 * q) ^ 2))).and
          ((TauCeti.tendsto_sqrt_two_mul_log_log_atTop.comp hT).eventually_gt_atTop 0)))))).mono
    fun j hj ↦ ?_)
  obtain ⟨hAj, hUj, h1, hT0, hr, ha⟩ := hj
  simp only [Function.comp_apply] at hAj hUj ha ⊢
  rw [div_lt_iff₀ hT0] at hr
  -- `√(2 * B (n j) * log (log (B (n j)))) ≤ (3 / 2) * q * √(2 * T * log (log T))` with
  -- `T = B (n (j + 1))`, so `S T > (1 - 2 * q - 3 * q) * √(2 * T * log (log T))`.
  have ham := TauCeti.sqrt_two_mul_log_log_le_mul_of_le (by positivity) (by linarith) h1 hr.le
  rw [le_div_iff₀ ha]
  nlinarith

/-- **The lower half of Kolmogorov's law of the iterated logarithm** (Kolmogorov 1929, §3). Let
`X` be an independent family of almost everywhere measurable real random variables with mean
`0`, let `B n = ∑ i < n, E[X i ^ 2]` and suppose `B n → ∞`. Suppose that `|X k| ≤ m k` almost
surely for constants `m k` with `m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then almost
surely the upper limit of `(∑ i < n, X i) / √(2 * B n * log (log (B n)))`, taken in `EReal`, is
at least `1`. -/
theorem ae_one_le_limsup_sum_div_sqrt_two_mul_variance_log_log (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0)
    (hb : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ m k) (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P)
    (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, 1 ≤ limsup (fun n ↦
      (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop := by
  -- The bounds `1 - 5 / (k + 3)` tend to `1`.
  have h := ae_all_iff.2
    (ae_frequently_le_sum_div_sqrt_two_mul_variance_log_log h_indep hX hmean hb hB hBtop hm)
  filter_upwards [h] with ω hω
  have hlim : Tendsto (fun k : ℕ ↦ ((1 - 5 * ((k : ℝ) + 3)⁻¹ : ℝ) : EReal)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 3
        tendsto_natCast_atTop_atTop)
    have h1 := (h0.const_mul 5).const_sub 1
    rw [mul_zero, sub_zero] at h1
    simpa only [EReal.coe_one, Function.comp_def] using
      (continuous_coe_real_ereal.tendsto 1).comp h1
  exact le_of_tendsto' hlim fun k ↦ le_limsup_of_frequently_le
    ((hω k).mono fun n hn ↦ EReal.coe_le_coe_iff.2 hn)

/-- **The lower limit in Kolmogorov's law of the iterated logarithm is at most `-1`.** Let `X`
be an independent family of almost everywhere measurable real random variables with mean `0`,
let `B n = ∑ i < n, E[X i ^ 2]` and suppose `B n → ∞`. Suppose that `|X k| ≤ m k` almost surely
for constants `m k` with `m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then almost surely
the lower limit of `(∑ i < n, X i) / √(2 * B n * log (log (B n)))`, taken in `EReal`, is at most
`-1`. -/
theorem ae_liminf_sum_div_sqrt_two_mul_variance_log_log_le_neg_one (h_indep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hmean : ∀ k, P[X k] = 0)
    (hb : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ m k) (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P)
    (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, liminf (fun n ↦
      (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal)) atTop ≤ -1 := by
  have h := ae_one_le_limsup_sum_div_sqrt_two_mul_variance_log_log (X := -X)
    (h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg) (fun k ↦ (hX k).neg)
    (fun k ↦ by simpa [integral_neg] using hmean k)
    (fun k ↦ (hb k).mono fun ω hω ↦ by simpa only [Pi.neg_apply, abs_neg] using hω)
    (fun n ↦ by simpa only [Pi.neg_apply, neg_sq] using hB n) hBtop hm
  filter_upwards [h] with ω hω
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div, EReal.coe_neg] at hω
  rw [EReal.le_neg, ← EReal.limsup_neg]
  exact hω

/-- **Kolmogorov's law of the iterated logarithm** (Kolmogorov 1929, conditions I and II on
p. 126, and §§2–3). Let `X` be an independent family of almost everywhere measurable real random
variables with mean `0`, let `B n = ∑ i < n, E[X i ^ 2]` and suppose `B n → ∞`. Suppose that
`|X k| ≤ m k` almost surely for constants `m k` with
`m k / √(B (k + 1) / log (log (B (k + 1)))) → 0`. Then almost surely the upper limit of
`(∑ i < n, X i) / √(2 * B n * log (log (B n)))` is `1` and its lower limit is `-1`, both taken in
`EReal`. -/
theorem kolmogorov_lil (h_indep : iIndepFun X P) (hX : ∀ k, AEMeasurable (X k) P)
    (hmean : ∀ k, P[X k] = 0) (hb : ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ m k)
    (hB : ∀ n, B n = ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P) (hBtop : Tendsto B atTop atTop)
    (hm : Tendsto (fun k ↦ m k / √(B (k + 1) / log (log (B (k + 1))))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P,
      limsup (fun n ↦ (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal))
          atTop = 1 ∧
        liminf (fun n ↦ (((∑ i ∈ range n, X i ω) / √(2 * B n * log (log (B n))) : ℝ) : EReal))
          atTop = -1 := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hL2 (k : ℕ) : MemLp (X k) 2 P := MemLp.of_bound (hX k).aestronglyMeasurable (m k)
    ((hb k).mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  filter_upwards [h_indep.ae_limsup_sum_div_sqrt_two_mul_variance_log_log_le_one hL2 hmean
      (fun k ↦ (hb k).mono fun ω hω ↦ (le_abs_self _).trans hω) hB hBtop hm,
    h_indep.ae_one_le_limsup_sum_div_sqrt_two_mul_variance_log_log hX hmean hb hB hBtop hm,
    h_indep.ae_neg_one_le_liminf_sum_div_sqrt_two_mul_variance_log_log hL2 hmean
      (fun k ↦ (hb k).mono fun ω hω ↦ (neg_le_of_abs_le hω)) hB hBtop hm,
    h_indep.ae_liminf_sum_div_sqrt_two_mul_variance_log_log_le_neg_one hX hmean hb hB hBtop hm]
    with ω h₁ h₂ h₃ h₄
  exact ⟨le_antisymm h₁ h₂, le_antisymm h₄ h₃⟩

end ProbabilityTheory.iIndepFun
