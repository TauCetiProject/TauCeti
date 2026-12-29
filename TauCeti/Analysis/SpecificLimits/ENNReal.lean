/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Instances.ENNReal

/-!
# Specific limits of sequences in `ℝ≥0∞`

## Main results

* `ENNReal.tendsto_natCast_div_add_atTop`: `n / (n + c) → 1` for finite `c`, the counterpart in
  `ℝ≥0∞` of Mathlib's `tendsto_natCast_div_add_atTop`, which is about division semirings.
* `ENNReal.exists_eventually_one_sub_le_div_of_liminf_pow_pos`: if `p nⁿ` has a positive lower
  limit, then `1 - p n = O(1 / n)`.
* `ENNReal.tsum_pow_mul_lt_top_of_le_mul_add`: if `a 0` and `M` are finite, `q * M < 1` and
  `a (n + 1) ≤ q * a n + b n`, then the convergence of `∑ Mⁿ bₙ` implies that of `∑ Mⁿ aₙ`.
* `ENNReal.tsum_pow_mul_lt_top_of_le_mul_sq_add`: if `a 0`, `K` and `M` are finite, `a` tends to `0`
  and `a (n + 1) ≤ K * a n ^ 2 + b n`, then the convergence of `∑ Mⁿ bₙ` implies that of `∑ Mⁿ aₙ`.
* `ENNReal.tsum_pow_mul_pow_pow_lt_top`: `∑ Mⁿ x ^ (kⁿ)` converges for finite `M`, `x < 1` and
  natural `k > 1`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- For finite `c`, the sequence `n / (n + c)` tends to `1` in `ℝ≥0∞`. For `c = ∞` it is `0`. -/
theorem tendsto_natCast_div_add_atTop {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / (n + c)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 + c / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat hc)
  have hinv := tendsto_inv_iff.2 h
  rw [inv_one] at hinv
  refine hinv.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← ENNReal.div_self hn0 (natCast_ne_top n), ← ENNReal.add_div,
    ENNReal.inv_div (.inl (natCast_ne_top n)) (.inl hn0)]

/-- If the powers `p nⁿ` have a positive lower limit, then `1 - p n = O(1 / n)`. The subtraction is
truncated, so the terms with `p n > 1` satisfy the bound trivially. -/
theorem exists_eventually_one_sub_le_div_of_liminf_pow_pos {p : ℕ → ℝ≥0∞}
    (h : 0 < liminf (fun n ↦ p n ^ n) atTop) :
    ∃ K : ℝ≥0, ∀ᶠ n : ℕ in atTop, 1 - p n ≤ K / n := by
  obtain ⟨ε, hε0, hεL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hε0
  refine ⟨(-Real.log ε).toNNReal, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hεL, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rcases le_total 1 (p n) with hp | hp
  · simp [tsub_eq_zero_of_le hp]
  lift p n to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hp with q
  -- `ε < qⁿ ≤ exp (-n (1 - q))`
  have hq : (ε : ℝ) < q ^ n := by exact_mod_cast hn
  have hexp : (q : ℝ) ^ n ≤ Real.exp (-(n * (1 - q))) := by
    have h := Real.one_sub_div_pow_le_exp_neg (n := n) (t := n * (1 - q))
      (mul_le_of_le_one_right hn0'.le (sub_le_self _ q.coe_nonneg))
    rwa [mul_div_cancel_left₀ _ hn0'.ne', sub_sub_self] at h
  have hlog : (n : ℝ) * (1 - q) ≤ -Real.log ε := by
    have := (Real.log_lt_iff_lt_exp hε).2 (hq.trans_le hexp)
    linarith
  rw [← ENNReal.ofReal_coe_nnreal (p := q), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ q.coe_nonneg, ← ENNReal.ofReal_natCast n,
    ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_div_of_pos hn0']
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hn0').2 hlog)

/-- **Summability along a linear recursion.** Let `a 0` be finite and
`a (n + 1) ≤ q * a n + b n`. For every finite weight `M` with `q * M < 1`, if `∑ Mⁿ bₙ` is finite
then so is `∑ Mⁿ aₙ`. -/
theorem tsum_pow_mul_lt_top_of_le_mul_add {a b : ℕ → ℝ≥0∞} {q M : ℝ≥0∞} (hM : M ≠ ∞)
    (hqM : q * M < 1) (ha : a 0 ≠ ∞) (hstep : ∀ n, a (n + 1) ≤ q * a n + b n)
    (hb : ∑' n, M ^ n * b n ≠ ∞) : ∑' n, M ^ n * a n < ∞ := by
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simpa using ha.lt_top
  -- Enlarge `q` to a nonzero ratio `r`, by which `b` can be divided.
  have hlt (r : ℝ≥0∞) : r < 1 / M ↔ r * M < 1 := ENNReal.lt_div_iff_mul_lt (.inl hM0) (.inl hM)
  obtain ⟨r, hqr, hr⟩ := exists_between ((hlt q).2 hqM)
  have hr0 : r ≠ 0 := hqr.ne_bot
  have hrM : r * M < 1 := (hlt r).1 hr
  have hrec (n : ℕ) : a (n + 1) ≤ r * (a n + r⁻¹ * b n) := by
    rw [mul_add, ENNReal.mul_inv_cancel_left hr0 hr.ne_top]
    exact (hstep n).trans (by gcongr)
  refine (ENNReal.tsum_pow_mul_le_of_le_mul_add hrM hrec).trans_lt ?_
  simp_rw [mul_left_comm _ r⁻¹, ENNReal.tsum_mul_left]
  exact mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hrM)) (add_lt_top.2 ⟨ha.lt_top,
    mul_lt_top (hrM.trans one_lt_top) (mul_lt_top (ENNReal.inv_lt_top.2
      (pos_iff_ne_zero.2 hr0)) hb.lt_top)⟩)

/-- **Summability along a quadratic recursion.** Let `a` tend to `0`, with `a 0` finite, and
satisfy `a (n + 1) ≤ K * a n ^ 2 + b n` with `K` finite. For every finite weight `M`, however large,
if `∑ Mⁿ bₙ` is finite then so is `∑ Mⁿ aₙ`: once `K * a n` is small, the quadratic term contracts
faster than the weight grows. -/
theorem tsum_pow_mul_lt_top_of_le_mul_sq_add {a b : ℕ → ℝ≥0∞} {K M : ℝ≥0∞} (hK : K ≠ ∞)
    (hM : M ≠ ∞) (ha₀ : a 0 ≠ ∞) (h0 : Tendsto a atTop (𝓝 0))
    (hstep : ∀ n, a (n + 1) ≤ K * a n ^ 2 + b n) (hb : ∑' n, M ^ n * b n ≠ ∞) :
    ∑' n, M ^ n * a n < ∞ := by
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simpa using ha₀.lt_top
  have ha (n : ℕ) : a n ≠ ∞ := by
    induction n with
    | zero => exact ha₀
    | succ n ih =>
      have hbn : b n ≠ ∞ := fun h ↦ _root_.ne_top_of_tsum_ne_top hb n <| by
        rw [h, mul_top (pow_ne_zero n hM0)]
      exact ne_top_of_le_ne_top (add_ne_top.2 ⟨mul_ne_top hK (pow_ne_top ih), hbn⟩) (hstep n)
  -- A contraction ratio `q` with `q * M < 1`, which bounds `K * a n` from an index `n₀` on.
  obtain ⟨q, hq0, hqM⟩ : ∃ q : ℝ≥0∞, 0 < q ∧ q * M < 1 := by
    obtain ⟨q, hq0, hq⟩ := exists_between (ENNReal.div_pos one_ne_zero hM)
    exact ⟨q, hq0, (ENNReal.lt_div_iff_mul_lt (.inl hM0) (.inl hM)).1 hq⟩
  have hKa : Tendsto (fun n ↦ K * a n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h0 (.inr hK)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hKa.eventually_le_const hq0)
  have hshift (c : ℕ → ℝ≥0∞) : ∑' k, M ^ (k + n₀) * c (k + n₀) =
      M ^ n₀ * ∑' k, M ^ k * c (k + n₀) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_add, mul_right_comm, mul_comm]
  have hb' : ∑' k, M ^ k * b (k + n₀) ≠ ∞ := by
    refine fun h ↦ hb (top_unique ?_)
    rw [← mul_top (pow_ne_zero n₀ hM0), ← h, ← hshift b]
    exact tsum_comp_le_tsum_of_injective (add_left_injective n₀) fun n ↦ M ^ n * b n
  have htail : ∑' k, M ^ k * a (k + n₀) < ∞ := by
    refine tsum_pow_mul_lt_top_of_le_mul_add hM hqM (ha _) (fun k ↦ ?_) hb'
    rw [add_right_comm]
    refine (hstep _).trans (add_le_add_left ?_ _)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_left (hn₀ _ (Nat.le_add_left _ _)) _
  rw [← Summable.sum_add_tsum_nat_add' (k := n₀) CompleteLattice.summable, hshift a]
  exact add_lt_top.2 ⟨sum_lt_top.2 fun n _ ↦ mul_lt_top (pow_lt_top hM.lt_top) (ha n).lt_top,
    mul_lt_top (pow_lt_top hM.lt_top) htail⟩

/-- **Doubly exponential decay is summable against every geometric weight.** The series
`∑ Mⁿ x ^ (kⁿ)` converges for every finite `M`, every `x < 1` and every natural `k > 1`. -/
theorem tsum_pow_mul_pow_pow_lt_top {x M : ℝ≥0∞} {k : ℕ} (hM : M ≠ ∞) (hx : x < 1) (hk : 1 < k) :
    ∑' n, M ^ n * x ^ k ^ n < ∞ := by
  refine tsum_pow_mul_lt_top_of_le_mul_sq_add (K := 1) (b := 0) one_ne_top hM
    (by simpa using hx.ne_top)
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hx).comp
      (tendsto_pow_atTop_atTop_of_one_lt hk)) (fun n ↦ ?_) (by simp)
  rw [one_mul, Pi.zero_apply, add_zero, ← pow_mul, pow_succ]
  exact pow_le_pow_right_of_le_one hx.le (Nat.mul_le_mul_left _ hk)

end ENNReal
