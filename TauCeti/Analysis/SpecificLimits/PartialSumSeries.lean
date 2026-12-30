/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Order.Filter.AtTopBot.EventuallyMonotone

/-!
# Power series and partial sums of the coefficients

If the real or complex power series `∑ a n x ^ n` converges at a point `x` with `‖x‖ < 1`, then the
power series of the partial sums `a 0 + ⋯ + a n` converges at `x` to `(∑ a n x ^ n) / (1 - x)`.

Let `∑ a n x ^ n` be real and convergent for `0 < x < 1`. If the coefficients have eventually one
sign, then the partial sum up to `y` is `O(∑ a n (1 - 1 / y) ^ n)` as `y → ∞`. When all
coefficients are nonnegative, this holds for `y ≥ 2` with the constant `4`. In general the power
series and the partial sums may both tend to `0`, and the first coefficients then matter. The proof
is by induction on the index `N` from which on the coefficients are nonnegative. If some partial sum
with index at least `N - 1` is positive, the power series stays away from `0`, and the first `N`
coefficients contribute `O(1)`. Otherwise the negatives of the partial sums are nonnegative from
`N - 1` on and eventually nonincreasing, and the claim for them implies the claim for `a`.

## Main results

* `TauCeti.hasSum_sum_range_mul_pow`: the power series of the partial sums.
* `TauCeti.sum_range_natFloor_le_four_mul_tsum`: the bound for nonnegative coefficients.
* `TauCeti.isBigO_sum_range_natFloor_tsum`: the bound for coefficients of eventually one sign.
* `MonotoneOn.sub_mul_le_sum_range_sub`: a lower bound for the difference of two partial sums of an
  eventually nondecreasing sequence.
-/

public section

open Asymptotics Filter Finset

/-- If `u` is nondecreasing from `N` on, then the sum of `u` over `(n, m]`, taken with a minus sign
over `(m, n]` if `m < n`, is at least `(m - n) u n`. -/
theorem MonotoneOn.sub_mul_le_sum_range_sub {u : ℕ → ℝ} {N : ℕ} (hu : MonotoneOn u (Set.Ici N))
    {m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    ((m : ℝ) - n) * u n ≤ ∑ k ∈ range (m + 1), u k - ∑ k ∈ range (n + 1), u k := by
  rcases le_total n m with h | h
  · induction m, h using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      have h1 := hu hn (hn.trans (h.trans m.le_succ)) (h.trans m.le_succ)
      rw [sum_range_succ _ (m + 1)]
      push_cast
      linarith [ih (hn.trans h)]
  · induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have h1 := hu (hm.trans h) (hm.trans (h.trans n.le_succ)) n.le_succ
      have h2 : (0 : ℝ) ≤ n - m := sub_nonneg.2 (Nat.cast_le.2 h)
      rw [sum_range_succ _ (n + 1)]
      push_cast
      nlinarith [ih (hm.trans h)]

namespace TauCeti

/-- **The power series of the partial sums.** If `∑ a n x ^ n` is summable and
`‖x‖ < 1`, then `∑ (a 0 + ⋯ + a n) x ^ n = (∑ a n x ^ n) (1 - x)⁻¹`. -/
theorem hasSum_sum_range_mul_pow {𝕜 : Type*} [RCLike 𝕜] {a : ℕ → 𝕜} {x : 𝕜}
    (hx : ‖x‖ < 1) (ha : Summable fun n ↦ a n * x ^ n) :
    HasSum (fun n ↦ (∑ k ∈ range (n + 1), a k) * x ^ n) ((∑' n, a n * x ^ n) * (1 - x)⁻¹) := by
  have ha := summable_norm_iff.2 ha
  have hg := summable_norm_geometric_of_norm_lt_one hx
  rw [← tsum_geometric_of_norm_lt_one hx, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hg]
  refine (summable_norm_sum_mul_range_of_summable_norm ha hg).of_norm.hasSum.congr_fun fun n ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.1 hk)]

/-- **The partial sums are bounded by the power series.** If `a n ≥ 0` for all `n`, `y ≥ 2` and
`∑ a n x ^ n` converges at `x = 1 - 1 / y`, then the sum of the `a k` with `k ≤ y` is at most
`4 ∑ a n x ^ n`. -/
theorem sum_range_natFloor_le_four_mul_tsum {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {y : ℝ} (hy : 2 ≤ y)
    (hsum : Summable fun n ↦ a n * (1 - y⁻¹) ^ n) :
    ∑ k ∈ range (⌊y⌋₊ + 1), a k ≤ 4 * ∑' n, a n * (1 - y⁻¹) ^ n := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < 1 - y⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))
  have hx1 : 1 - y⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.2 hy0.le)
  have hterm (k : ℕ) : 0 ≤ a k * (1 - y⁻¹) ^ k := mul_nonneg (ha k) (pow_nonneg hx0.le k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (range (⌊y⌋₊ + 1))
    fun k _ ↦ hterm k) zero_le_four)
  rw [mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have hky : (k : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).1 (mem_range_succ_iff.1 hk)
  -- by Bernoulli's inequality `x ^ (y / 2) ≥ 1 / 2`, hence `x ^ k ≥ x ^ y ≥ 1 / 4`
  have h1 : 1 / 2 ≤ (1 - y⁻¹) ^ (y / 2) := by
    have := one_add_mul_self_le_rpow_one_add (s := -y⁻¹) (by linarith) (p := y / 2) (by linarith)
    rw [← sub_eq_add_neg, mul_neg, div_mul_eq_mul_div, mul_inv_cancel₀ hy0.ne'] at this
    linarith
  have h2 : 1 / 4 ≤ (1 - y⁻¹) ^ k := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hky)
    rw [← add_halves y, Real.rpow_add (by simpa using hx0), add_halves]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 (ha k)]

variable {a : ℕ → ℝ}

/-- The substitution `x = 1 - 1 / y` maps `y > 1` to `0 < x < 1`. -/
private theorem one_sub_inv_mem_Ioo {y : ℝ} (hy : 1 < y) : 1 - y⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ hy), sub_lt_self _ (by positivity)⟩

/-- If `a k ≥ 0` for `k ≥ N`, replacing the coefficients by their absolute values increases the
power series by at most `2 (|a 0| + ⋯ + |a (N - 1)|)`. -/
private theorem tsum_abs_mul_pow_le {N : ℕ} (ha : ∀ k ≥ N, 0 ≤ a k) {x : ℝ} (hx : |x| ≤ 1) :
    ∑' n, |a n| * x ^ n ≤ ∑' n, a n * x ^ n + 2 * ∑ k ∈ range N, |a k| := by
  have he : HasSum (fun n ↦ (|a n| - a n) * x ^ n) (∑ k ∈ range N, (|a k| - a k) * x ^ k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [abs_of_nonneg (ha k (not_lt.1 (mem_range.not.1 hk))), sub_self, zero_mul]
  by_cases hsum : Summable fun n ↦ a n * x ^ n
  swap
  · -- neither series converges, and both sums are `0` by convention
    have hns : ¬ Summable fun n ↦ |a n| * x ^ n := fun h ↦ hsum <| by
      simpa only [← sub_mul, sub_sub_cancel] using h.sub he.summable
    rw [tsum_eq_zero_of_not_summable hns, tsum_eq_zero_of_not_summable hsum, zero_add]
    exact mul_nonneg zero_le_two (sum_nonneg fun k _ ↦ abs_nonneg _)
  have h := hsum.hasSum.add he
  simp only [← add_mul, add_sub_cancel] at h
  rw [h.tsum_eq, mul_sum]
  refine add_le_add_right (sum_le_sum fun k _ ↦ ?_) _
  refine (mul_le_of_le_one_right (sub_nonneg.2 (le_abs_self _))
    ((le_abs_self _).trans (abs_pow x k ▸ pow_le_one₀ (abs_nonneg x) hx))).trans ?_
  linarith [neg_abs_le (a k)]

/-- Let `f y` be the value of the power series at `1 - 1 / y`. If `a k ≥ 0` for `k ≥ N`, the partial
sum up to `y` and the value `f (y / 2)` are `O (f y + C)`, where `C` depends on the first `N`
coefficients and vanishes for `N = 0`. -/
private theorem isBigO_add_const {N : ℕ} (ha : ∀ k ≥ N, 0 ≤ a k)
    (hsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) :
    ((fun y : ℝ ↦ ∑ k ∈ range (⌊y⌋₊ + 1), a k) =O[atTop]
      fun y : ℝ ↦ ∑' n, a n * (1 - y⁻¹) ^ n + 2 * ∑ k ∈ range N, |a k|) ∧
      (fun y : ℝ ↦ ∑' n, a n * (1 - (y / 2)⁻¹) ^ n) =O[atTop]
        fun y : ℝ ↦ ∑' n, a n * (1 - y⁻¹) ^ n + 2 * ∑ k ∈ range N, |a k| := by
  have habs {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : Summable fun n ↦ |a n| * x ^ n := by
    simpa only [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _)] using (hsum x hx).abs
  have hle1 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : |x| ≤ 1 := (abs_of_pos hx.1).trans_le hx.2.le
  constructor
  · refine IsBigO.of_bound 4 ?_
    filter_upwards [eventually_ge_atTop 2] with y hy
    have hx := one_sub_inv_mem_Ioo (one_lt_two.trans_le hy)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_range_natFloor_le_four_mul_tsum (fun n ↦ abs_nonneg (a n)) hy (habs hx)).trans ?_
    exact mul_le_mul_of_nonneg_left ((tsum_abs_mul_pow_le ha (hle1 hx)).trans
      (le_abs_self _)) zero_le_four
  · refine IsBigO.of_bound' ?_
    filter_upwards [eventually_gt_atTop 2] with y hy
    have hy1 : 1 < y / 2 := by linarith
    have hx := one_sub_inv_mem_Ioo hy1
    have hx' := one_sub_inv_mem_Ioo (one_lt_two.trans hy)
    refine le_trans ?_ ((tsum_abs_mul_pow_le ha (hle1 hx')).trans (le_abs_self _))
    refine (norm_tsum_le_tsum_norm (hsum _ hx).norm).trans ?_
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)]
    refine (habs hx).tsum_le_tsum (fun n ↦ ?_) (habs hx')
    have h1 : 1 - (y / 2)⁻¹ ≤ 1 - y⁻¹ :=
      sub_le_sub_left (inv_anti₀ (by linarith) (by linarith)) _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le h1 n) (abs_nonneg _)

/-- If some partial sum `a 0 + ⋯ + a n` is positive and the later coefficients are nonnegative, then
constants are `O` of the power series. -/
private theorem isBigO_const_tsum {n : ℕ} (ha : ∀ k > n, 0 ≤ a k)
    (hpos : 0 < ∑ k ∈ range (n + 1), a k)
    (hsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) (C : ℝ) :
    (fun _ : ℝ ↦ C) =O[atTop] fun y : ℝ ↦ ∑' n, a n * (1 - y⁻¹) ^ n := by
  set S : ℝ := ∑ k ∈ range (n + 1), a k
  have hp : Tendsto (fun y : ℝ ↦ ∑ k ∈ range (n + 1), a k * (1 - y⁻¹) ^ k) atTop (nhds S) := by
    simpa using tendsto_finsetSum (range (n + 1)) fun k _ ↦
      ((tendsto_inv_atTop_zero.const_sub (1 : ℝ)).pow k).const_mul (a k)
  refine IsBigO.of_bound (|C| / (S / 2)) ?_
  filter_upwards [eventually_gt_atTop 1, hp.eventually_const_lt (half_lt_self hpos)] with y hy hpy
  have hx := one_sub_inv_mem_Ioo hy
  have hle := (hsum _ hx).sum_le_tsum (range (n + 1)) fun k hk ↦
    mul_nonneg (ha k (by rw [mem_range] at hk; omega)) (pow_nonneg hx.1.le k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hpos)]
  exact mul_le_mul_of_nonneg_left ((hpy.le.trans hle).trans (le_abs_self _)) (abs_nonneg C)

/-- Let `u` be nondecreasing and nonpositive from `N` on. If its partial sums are `O(F)` and
`F (y / 2) = O(F y)`, then `u ⌊y⌋ = O(F y / y)`. -/
private theorem isBigO_natFloor_of_sum_range {u : ℕ → ℝ} {N : ℕ} (hu : MonotoneOn u (Set.Ici N))
    (hneg : ∀ n ≥ N, u n ≤ 0) {F : ℝ → ℝ}
    (h1 : (fun y : ℝ ↦ ∑ k ∈ range (⌊y⌋₊ + 1), u k) =O[atTop] F)
    (h2 : (fun y ↦ F (y / 2)) =O[atTop] F) :
    (fun y : ℝ ↦ u ⌊y⌋₊) =O[atTop] fun y ↦ F y * y⁻¹ := by
  have hhalf : Tendsto (fun y : ℝ ↦ y / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have h3 := (h1.comp_tendsto hhalf).trans h2
  refine (IsBigO.of_bound 4 ?_).trans ((h3.sub h1).mul (isBigO_refl (fun y : ℝ ↦ y⁻¹) atTop))
  filter_upwards [eventually_ge_atTop 4, tendsto_nat_floor_atTop.eventually_ge_atTop N,
    (tendsto_nat_floor_atTop.comp hhalf).eventually_ge_atTop N] with y hy hn hm
  have hle := hu.sub_mul_le_sum_range_sub hm hn
  have hfl : (⌊y / 2⌋₊ : ℝ) ≤ y / 2 := Nat.floor_le (by linarith)
  have hfl' : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hy0 : 0 < y := by linarith
  rw [norm_mul, norm_inv, Real.norm_of_nonneg hy0.le, Real.norm_of_nonpos (hneg _ hn),
    ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hy0]
  have hn0 := hneg _ hn
  have := le_abs_self (∑ k ∈ range (⌊y / 2⌋₊ + 1), u k - ∑ k ∈ range (⌊y⌋₊ + 1), u k)
  simp only [Function.comp_apply, Real.norm_eq_abs] at hle ⊢
  nlinarith

/-- `isBigO_sum_range_natFloor_tsum` for coefficients that are nonnegative from `N` on, together
with the bound for the power series at `1 - 2 / y`, for the induction on `N`. -/
private theorem isBigO_sum_range_and_isBigO_tsum {N : ℕ} (ha : ∀ k ≥ N, 0 ≤ a k)
    (hsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) :
    ((fun y : ℝ ↦ ∑ k ∈ range (⌊y⌋₊ + 1), a k) =O[atTop] fun y : ℝ ↦ ∑' n, a n * (1 - y⁻¹) ^ n) ∧
      (fun y : ℝ ↦ ∑' n, a n * (1 - (y / 2)⁻¹) ^ n) =O[atTop]
        fun y : ℝ ↦ ∑' n, a n * (1 - y⁻¹) ^ n := by
  induction N generalizing a with
  | zero => simpa using isBigO_add_const ha hsum
  | succ N ih =>
    by_cases H : ∃ n ≥ N, 0 < ∑ k ∈ range (n + 1), a k
    · obtain ⟨n, hn, hpos⟩ := H
      have hO := (isBigO_refl _ _).add
        (isBigO_const_tsum (fun k hk ↦ ha k (by omega)) hpos hsum (2 * ∑ k ∈ range (N + 1), |a k|))
      exact ⟨(isBigO_add_const ha hsum).1.trans hO, (isBigO_add_const ha hsum).2.trans hO⟩
    push Not at H
    have hS {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) := hasSum_sum_range_mul_pow (a := a)
      (by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2) (hsum x hx)
    obtain ⟨h1, h2⟩ := ih (a := fun n ↦ -∑ k ∈ range (n + 1), a k)
      (fun n hn ↦ neg_nonneg.2 (H n hn)) fun x hx ↦ by
        simpa only [neg_mul] using (hS hx).summable.neg
    -- the power series of the negatives of the partial sums, at `1 - 1 / y`
    have hF {y : ℝ} (hy : 1 < y) : ∑' n, (-∑ k ∈ range (n + 1), a k) * (1 - y⁻¹) ^ n =
        -((∑' n, a n * (1 - y⁻¹) ^ n) * y) := by
      simp only [neg_mul, tsum_neg]
      rw [(hS (one_sub_inv_mem_Ioo hy)).tsum_eq, sub_sub_cancel, inv_inv]
    have hdiv : (fun y : ℝ ↦ (∑' n, (-∑ k ∈ range (n + 1), a k) * (1 - y⁻¹) ^ n) * y⁻¹) =O[atTop]
        fun y : ℝ ↦ ∑' n, a n * (1 - y⁻¹) ^ n := by
      refine IsBigO.of_bound' ?_
      filter_upwards [eventually_gt_atTop 1] with y hy
      rw [hF hy, neg_mul, norm_neg, mul_inv_cancel_right₀ (by positivity)]
    constructor
    · refine (isBigO_natFloor_of_sum_range (N := N + 1) (monotoneOn_nat_Ici_of_le_succ
        fun n hn ↦ ?_) (fun n hn ↦ H n (by omega)) ?_ h2).trans hdiv
      · rw [sum_range_succ _ (n + 1)]
        exact le_add_of_nonneg_right (ha _ (Nat.le_succ_of_le hn))
      · simpa only [sum_neg_distrib, isBigO_neg_left] using h1
    · refine (IsBigO.of_bound 2 ?_).trans ((h2.mul (isBigO_refl (·⁻¹) atTop)).trans hdiv)
      filter_upwards [eventually_gt_atTop 2] with y hy
      rw [hF (by linarith), neg_mul, norm_neg, mul_assoc, norm_mul _ (y / 2 * y⁻¹),
        show y / 2 * y⁻¹ = 1 / 2 by field_simp,
        Real.norm_of_nonneg one_half_pos.le]
      linarith

/-- **The partial sums are bounded by the power series, for coefficients of eventually one sign.**
If the `a n` are eventually nonnegative, or eventually nonpositive, and `∑ a n x ^ n` converges for
`0 < x < 1`, then the sum of the `a k` with `k ≤ y` is `O(∑ a n (1 - 1 / y) ^ n)` as `y → ∞`. -/
theorem isBigO_sum_range_natFloor_tsum (ha : (∀ᶠ n in atTop, 0 ≤ a n) ∨ ∀ᶠ n in atTop, a n ≤ 0)
    (hsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) :
    (fun y : ℝ ↦ ∑ k ∈ range (⌊y⌋₊ + 1), a k) =O[atTop]
      fun y : ℝ ↦ ∑' n, a n * (1 - y⁻¹) ^ n := by
  obtain ha | ha := ha
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ha
    exact (isBigO_sum_range_and_isBigO_tsum hN hsum).1
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ha
    have h := (isBigO_sum_range_and_isBigO_tsum (a := fun n ↦ -a n)
      (fun k hk ↦ neg_nonneg.2 (hN k hk))
      fun x hx ↦ by simpa only [neg_mul] using (hsum x hx).neg).1
    simpa only [neg_mul, tsum_neg, sum_neg_distrib, isBigO_neg_left, isBigO_neg_right] using h

end TauCeti
