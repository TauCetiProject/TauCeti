/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Comparisons of powers and logarithms

For a base `b ∈ (0, 1)`, a positive real `x` and natural numbers `m` and `n` with `0 < n`, the
comparison of `x ^ n` with `b ^ m` is a comparison of `Real.logb b x` with the ratio `m / n`. The
inequalities reverse because `Real.logb b` is antitone for such a base. In the same way, the
integer floor `⌊logb b x⌋` is the largest integer `n` with `x ≤ b ^ n`.

For a base `b > 0`, `b ≠ 1` and `0 < A`, raising `b` to a sum plus `logb b A` splits off the
factor `A` and turns the sum into a product of powers of `b`.

For a base greater than one, the integer floor of the logarithm locates any positive real
number between consecutive integer powers. The natural floor does the same for real numbers
at least one. These intervals support dyadic decompositions and convergence estimates.

## Main results

* `Real.pow_le_pow_iff_div_le_logb_of_base_lt_one`: `x ^ n ≤ b ^ m ↔ m / n ≤ logb b x`.
* `Real.pow_le_pow_iff_logb_le_div_of_base_lt_one`: `b ^ m ≤ x ^ n ↔ logb b x ≤ m / n`.
* `Real.le_floor_logb_iff_zpow_le_of_base_lt_one`: `n ≤ ⌊logb b x⌋ ↔ x ≤ b ^ n` for `n : ℤ`.
* `Real.mem_Ico_zpow_floor_logb`: `x ∈ [b ^ ⌊logb b x⌋, b ^ (⌊logb b x⌋ + 1))` for
  `1 < b` and `0 < x`.
* `Real.logb_zpow_self`: `logb b (b ^ n) = n` for `n : ℤ` and a base `b > 0`, `b ≠ 1`.
* `Real.abs_logb_multiset_prod_le`: if `|logb b x| ≤ c` for the `k` elements `x` of a multiset, then
  the product of the multiset satisfies the bound `k * c`.
* `Real.rpow_sum_add_logb`: `b ^ (∑ t ∈ s, a t + logb b A) = A * ∏ t ∈ s, b ^ a t`.
* `Real.rpow_logb_sub_natCast`: `b ^ (logb b x - n) = x / b ^ n` for a base `b > 0`, `b ≠ 1`,
  `0 < x` and `n : ℕ`.
* `Real.rpow_logb_comm`: `a ^ logb b c = c ^ logb b a` for `0 < a` and `0 < c`.
* `Real.exists_rpow_div_pow_btwn`: for `1 < b` and a natural number `p > 1`, the values
  `b ^ (m / p ^ n)` with `m : ℤ` and `n : ℕ` are dense in the nonnegative real numbers.
* `Real.pow_natFloor_logb_le_self`: `b ^ ⌊logb b x⌋₊ ≤ x` for `1 < b` and `1 ≤ x`.
* `Real.lt_pow_natFloor_logb_add_one`: `x < b ^ (⌊logb b x⌋₊ + 1)` for `1 < b` and `0 < x`.
* `Real.le_pow_natCeil_logb`: `x ≤ b ^ ⌈logb b x⌉₊` for `1 < b`.
* `Real.natFloor_logb_add_one_mul_log_le`: `(⌊logb b x⌋₊ + 1) * log b ≤ log x + log b` for `1 ≤ x`.
* `Real.one_div_pow_floor_add_one_lt`: `(1 / b) ^ (⌊-log x / log b⌋₊ + 1) < x` for `1 < b` and
  `0 < x`.
* `Real.one_div_pow_ceil_le`: `(1 / b) ^ ⌈logb b x⁻¹⌉₊ ≤ x` for `1 < b` and `0 < x`.
* `Real.le_natFloor_logb_iff_pow_le`, `Real.natFloor_logb_lt_iff_lt_pow`: threshold comparisons
  between `⌊logb b x⌋₊` and `n ≠ 0` for `1 < b` and `0 ≤ x`.
* `Real.natFloor_logb_eq_iff_mem_Ico`, `Real.natFloor_logb_eq_of_mem_Ico`,
  `Real.mem_Ico_pow_natFloor_logb`: interval `[b ^ n, b ^ (n + 1))` characterizations of
  `⌊logb b x⌋₊`.
* `Real.natFloor_logb_pow_self`: `⌊logb b (b ^ n)⌋₊ = n` for `1 < b` and `n : ℕ`.
* `Real.natFloor_logb_eq_natLog_natFloor`: `⌊logb b x⌋₊ = Nat.log b ⌊x⌋₊` for `b : ℕ` and
  `0 ≤ x`.
* `Real.one_add_logb_le_log_sq_div_two_of_le_pow`: a quadratic log bound for an argument
  bounded by a power.
* `Real.natLog_natFloor_exp`: `Nat.log b ⌊exp t⌋₊ = ⌊t / log b⌋₊` for `b : ℕ` and `t : ℝ`.
* `Real.natLog_le_log_div_log`: `Nat.log b n ≤ log n / log c` for `1 < c ≤ b`.
* `Real.exists_prod_natLog_add_one_mul_add_le_mul_log_pow`: a logarithmic bound for a
  product of affine functions of the base-`b` digit count.
* `Real.sum_le_card_mul_ceil_logb_two_mul`: the dyadic profile-sum estimate for a family
  of real lengths trapped dyadically from below.
-/

public section

namespace Real

variable {b x : ℝ} {m n : ℕ}

/-- A nontrivial positive base `b` has `logb b (b ^ n) = n` for an integer `n`. -/
@[simp]
theorem logb_zpow_self (b_pos : 0 < b) (b_ne_one : b ≠ 1) (n : ℤ) : logb b (b ^ n) = n := by
  rw [← rpow_intCast, logb_rpow b_pos b_ne_one]

/-- If `|logb b x| ≤ c` for all elements `x` of a multiset, then the product of the multiset
satisfies this bound with `c` multiplied by the number of elements. No element has to be nonzero,
because `logb b 0 = 0`. -/
theorem abs_logb_multiset_prod_le {c : ℝ} {s : Multiset ℝ} (h : ∀ x ∈ s, |logb b x| ≤ c) :
    |logb b s.prod| ≤ s.card * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    have h0 := add_nonneg ((abs_nonneg _).trans hs) ((abs_nonneg _).trans ha)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul]
    by_cases ha0 : a = 0
    · simpa [ha0] using h0
    by_cases hs0 : s.prod = 0
    · simpa [hs0] using h0
    rw [logb_mul ha0 hs0, add_comm]
    exact (abs_add_le _ _).trans (add_le_add hs ha)

/-- For a base `b ∈ (0, 1)` and `0 < x`, the power comparison `x ^ n ≤ b ^ m` is the lower bound
`m / n ≤ logb b x`. -/
theorem pow_le_pow_iff_div_le_logb_of_base_lt_one (b_pos : 0 < b) (b_lt_one : b < 1)
    (hx : 0 < x) (hn : 0 < n) : x ^ n ≤ b ^ m ↔ (m : ℝ) / n ≤ logb b x := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← logb_pow,
    le_logb_iff_rpow_le_of_base_lt_one b_pos b_lt_one (pow_pos hx n), rpow_natCast]

/-- For a base `b ∈ (0, 1)` and `0 < x`, the power comparison `b ^ m ≤ x ^ n` is the upper bound
`logb b x ≤ m / n`. -/
theorem pow_le_pow_iff_logb_le_div_of_base_lt_one (b_pos : 0 < b) (b_lt_one : b < 1)
    (hx : 0 < x) (hn : 0 < n) : b ^ m ≤ x ^ n ↔ logb b x ≤ (m : ℝ) / n := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm, ← logb_pow,
    logb_le_iff_le_rpow_of_base_lt_one b_pos b_lt_one (pow_pos hx n), rpow_natCast]

/-- For a base `b ∈ (0, 1)` and `0 < x`, the floor `⌊logb b x⌋` is the largest integer `n` with
`x ≤ b ^ n`. -/
theorem le_floor_logb_iff_zpow_le_of_base_lt_one (b_pos : 0 < b) (b_lt_one : b < 1)
    (hx : 0 < x) (n : ℤ) : n ≤ ⌊logb b x⌋ ↔ x ≤ b ^ n := by
  rw [Int.le_floor, le_logb_iff_rpow_le_of_base_lt_one b_pos b_lt_one hx, rpow_intCast]

/-- For `b > 1` and `x > 0`, the integer floor of the logarithm locates `x` between
consecutive integer powers of `b`, including when `x < 1`. -/
theorem mem_Ico_zpow_floor_logb (hb : 1 < b) (hx : 0 < x) :
    x ∈ Set.Ico (b ^ ⌊logb b x⌋) (b ^ (⌊logb b x⌋ + 1)) := by
  constructor
  · simpa only [rpow_intCast] using
      (le_logb_iff_rpow_le hb hx).mp (Int.floor_le (logb b x))
  · rw [← rpow_intCast]
    exact (logb_lt_iff_lt_rpow hb hx).mp (by exact_mod_cast Int.lt_floor_add_one (logb b x))

/-- For a base `b > 0`, `b ≠ 1` and `0 < A`, `b` raised to `∑ t ∈ s, a t + logb b A` is `A` times
the product of the `b ^ a t` over `t ∈ s`. -/
theorem rpow_sum_add_logb {α : Type*} {A : ℝ} (b_pos : 0 < b) (b_ne_one : b ≠ 1) (hA : 0 < A)
    (s : Finset α) (a : α → ℝ) :
    b ^ (∑ t ∈ s, a t + logb b A) = A * ∏ t ∈ s, b ^ a t := by
  rw [rpow_add b_pos, rpow_sum_of_pos b_pos, rpow_logb b_pos b_ne_one hA, mul_comm]

/-- For a base `b > 0`, `b ≠ 1` and `0 < x`, `b` raised to `logb b x - n` is `x / b ^ n`, for a
natural number `n`. -/
theorem rpow_logb_sub_natCast (b_pos : 0 < b) (b_ne_one : b ≠ 1) (hx : 0 < x) (n : ℕ) :
    b ^ (logb b x - n) = x / b ^ n := by
  rw [rpow_sub_natCast b_pos.ne', rpow_logb b_pos b_ne_one hx]

/-- Swapping the base and argument of an `rpow` with a `logb` exponent:
`a ^ logb b c = c ^ logb b a` for `0 < a` and `0 < c`. -/
theorem rpow_logb_comm {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a ^ logb b c = c ^ logb b a := by
  rw [rpow_def_of_pos ha, rpow_def_of_pos hc, logb, logb]
  congr 1
  ring

/-- For `b > 1` and a natural number `p > 1`, every interval `(x, y)` with `0 ≤ x` contains a
value `b ^ (m / p ^ n)` with `m : ℤ` and `n : ℕ`. -/
theorem exists_rpow_div_pow_btwn {p : ℕ} {y : ℝ} (hb : 1 < b) (hp : 1 < p) (hx : 0 ≤ x)
    (hxy : x < y) : ∃ (m : ℤ) (n : ℕ), x < b ^ ((m : ℝ) / p ^ n) ∧ b ^ ((m : ℝ) / p ^ n) < y := by
  -- shrink `(x, y)` to `(z, y)` with `z > 0`, and take logarithms
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  have hz : 0 < z := hx.trans_lt hxz
  have hlog : logb b z < logb b y := logb_lt_logb hb hz hzy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (logb b y - logb b z)⁻¹
    (by exact_mod_cast hp : (1 : ℝ) < p)
  obtain ⟨m, hlt, hgt⟩ := exists_div_btwn hlog (n := p ^ n) (by exact_mod_cast hn)
  push_cast at hlt hgt
  exact ⟨m, n, hxz.trans ((logb_lt_iff_lt_rpow hb hz).mp hlt),
    (lt_logb_iff_rpow_lt hb (hz.trans hzy)).mp hgt⟩

/-- For `b > 1` and `x ≥ 1`, the power of `b` at the natural floor of `logb b x` is at most
`x`. -/
theorem pow_natFloor_logb_le_self (hb : 1 < b) (hx : 1 ≤ x) : b ^ ⌊logb b x⌋₊ ≤ x := by
  simpa only [rpow_natCast] using
    (le_logb_iff_rpow_le hb (zero_lt_one.trans_le hx)).mp (Nat.floor_le (logb_nonneg hb hx))

/-- For `b > 1` and `0 < x`, `x` is less than the power of `b` one past the natural floor of
`logb b x`. -/
theorem lt_pow_natFloor_logb_add_one (hb : 1 < b) (hx : 0 < x) :
    x < b ^ (⌊logb b x⌋₊ + 1) := by
  rw [← rpow_natCast]
  apply (logb_lt_iff_lt_rpow hb hx).mp
  push_cast
  exact Nat.lt_floor_add_one (logb b x)

/-- For `b > 1`, `x` is at most the power of `b` at the natural ceiling of `logb b x`. -/
theorem le_pow_natCeil_logb (hb : 1 < b) (x : ℝ) : x ≤ b ^ ⌈logb b x⌉₊ := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (pow_pos (zero_lt_one.trans hb) _).le
  rw [← rpow_natCast]
  exact (logb_le_iff_le_rpow hb hx).mp (Nat.le_ceil _)

/-- For `x ≥ 1` and each real `b`, `(⌊logb b x⌋₊ + 1) * log b` is at most `log x + log b`. -/
theorem natFloor_logb_add_one_mul_log_le (b : ℝ) (hx : 1 ≤ x) :
    (⌊logb b x⌋₊ + 1) * log b ≤ log x + log b := by
  rw [add_one_mul]
  refine add_le_add_left ?_ _
  rcases le_or_gt (log b) 0 with hb | hb
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hb).trans (log_nonneg hx)
  · exact (le_div_iff₀ hb).1 (Nat.floor_le (div_nonneg (log_nonneg hx) hb.le))

/-- For `b > 1` and `0 < x`, `(1 / b) ^ (⌊-log x / log b⌋₊ + 1)` is less than `x`. -/
theorem one_div_pow_floor_add_one_lt (hx : 0 < x) (hb : 1 < b) :
    (1 / b) ^ (⌊-log x / log b⌋₊ + 1) < x := by
  rw [← log_inv, log_div_log, one_div, inv_pow,
    inv_lt_comm₀ (pow_pos (zero_lt_one.trans hb) _) hx]
  exact lt_pow_natFloor_logb_add_one hb (inv_pos.2 hx)

/-- For `b > 1` and `0 < x`, `(1 / b) ^ ⌈logb b x⁻¹⌉₊` is at most `x`. -/
theorem one_div_pow_ceil_le (hx : 0 < x) (hb : 1 < b) : (1 / b) ^ ⌈logb b x⁻¹⌉₊ ≤ x := by
  rw [one_div, inv_pow, inv_le_comm₀ (pow_pos (zero_lt_one.trans hb) _) hx]
  exact le_pow_natCeil_logb hb _

/-- For `b > 1`, `x ≥ 0`, and `n ≠ 0`, `n ≤ ⌊logb b x⌋₊` if and only if `b ^ n ≤ x`. -/
theorem le_natFloor_logb_iff_pow_le (hb : 1 < b) (hx : 0 ≤ x) (hn : n ≠ 0) :
    n ≤ ⌊logb b x⌋₊ ↔ b ^ n ≤ x := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp [hn, pow_pos (zero_lt_one.trans hb) n]
  · rw [Nat.le_floor_iff' hn, le_logb_iff_rpow_le hb hx0, rpow_natCast]

/-- For `b > 1`, `x ≥ 0`, and `n ≠ 0`, `⌊logb b x⌋₊ < n` if and only if `x < b ^ n`. -/
theorem natFloor_logb_lt_iff_lt_pow (hb : 1 < b) (hx : 0 ≤ x) (hn : n ≠ 0) :
    ⌊logb b x⌋₊ < n ↔ x < b ^ n := by
  rw [← not_le, le_natFloor_logb_iff_pow_le hb hx hn, not_le]

/-- For `b > 1` and `x ≥ 1`, `⌊logb b x⌋₊ = n` if and only if `x ∈ [b ^ n, b ^ (n + 1))`. -/
theorem natFloor_logb_eq_iff_mem_Ico (hb : 1 < b) (hx : 1 ≤ x) :
    ⌊logb b x⌋₊ = n ↔ x ∈ Set.Ico (b ^ n) (b ^ (n + 1)) := by
  rw [Nat.floor_eq_iff (logb_nonneg hb hx), Set.mem_Ico,
    le_logb_iff_rpow_le hb (zero_lt_one.trans_le hx),
    logb_lt_iff_lt_rpow hb (zero_lt_one.trans_le hx), rpow_natCast, ← Nat.cast_add_one,
    rpow_natCast]

/-- If `b > 1` and `x ∈ [b ^ n, b ^ (n + 1))`, then `⌊logb b x⌋₊ = n`. -/
theorem natFloor_logb_eq_of_mem_Ico (hb : 1 < b)
    (hx : x ∈ Set.Ico (b ^ n) (b ^ (n + 1))) :
    ⌊logb b x⌋₊ = n :=
  (natFloor_logb_eq_iff_mem_Ico hb ((one_le_pow₀ hb.le).trans hx.1)).2 hx

/-- For `b > 1` and `x ≥ 1`, `x` lies in `[b ^ ⌊logb b x⌋₊, b ^ (⌊logb b x⌋₊ + 1))`. -/
theorem mem_Ico_pow_natFloor_logb (hb : 1 < b) (hx : 1 ≤ x) :
    x ∈ Set.Ico (b ^ ⌊logb b x⌋₊) (b ^ (⌊logb b x⌋₊ + 1)) :=
  (natFloor_logb_eq_iff_mem_Ico hb hx).mp rfl

/-- For `b > 1` and `n : ℕ`, `⌊logb b (b ^ n)⌋₊ = n`. -/
@[simp]
theorem natFloor_logb_pow_self (hb : 1 < b) (n : ℕ) : ⌊logb b (b ^ n)⌋₊ = n := by
  rw [← rpow_natCast, logb_rpow (zero_lt_one.trans hb) hb.ne', Nat.floor_natCast]

/-- For a natural base `b` and `0 ≤ x`, the natural floor of `logb b x` equals `Nat.log b ⌊x⌋₊`.
This extends `Real.natFloor_logb_natCast` from natural numbers to nonnegative reals. -/
theorem natFloor_logb_eq_natLog_natFloor (b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ⌊logb b x⌋₊ = Nat.log b ⌊x⌋₊ := by
  rw [← Int.floor_toNat, floor_logb_natCast hx]
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [Int.log_of_one_le_right b hx1, Int.toNat_natCast]
  · rw [Int.log_of_right_le_one b hx1.le, Int.toNat_of_nonpos (by simp),
      Nat.floor_eq_zero.mpr hx1, Nat.log_zero_right]

/-- If `0 < y ≤ b^k`, `p ≥ 2`, and `log b ≥ 4k + 2`, then `1 + logb p y` is bounded
by half the square of `log b`. -/
theorem one_add_logb_le_log_sq_div_two_of_le_pow {p b y : ℝ} {k : ℕ} (hp : 2 ≤ p)
    (hL : 4 * (k : ℝ) + 2 ≤ log b) (hy : 0 < y) (hcap : y ≤ b ^ k) :
    1 + logb p y ≤ log b ^ 2 / 2 := by
  have hL₁ : 1 ≤ log b := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hL₀ : 0 ≤ log b := zero_le_one.trans hL₁
  have hlogp : 1 / 2 ≤ log p := by
    simpa only [sub_add_cancel] using one_half_le_log_add_two (sub_nonneg.mpr hp)
  have hlogp₀ : 0 < log p := by linarith
  have hlog : logb p y ≤ 2 * (k : ℝ) * log b := by
    rw [← log_div_log, div_le_iff₀ hlogp₀]
    have hlogy := (log_le_log hy hcap).trans_eq (log_pow b k)
    have hmul := mul_le_mul_of_nonneg_left hlogp (mul_nonneg (Nat.cast_nonneg k) hL₀)
    nlinarith only [hlogy, hmul]
  nlinarith only [hlog, hL₁, mul_le_mul_of_nonneg_right hL hL₀]

/-- For a natural base `b` and any real `t`, `Nat.log b ⌊exp t⌋₊ = ⌊t / log b⌋₊`. -/
theorem natLog_natFloor_exp (b : ℕ) (t : ℝ) : Nat.log b ⌊exp t⌋₊ = ⌊t / log b⌋₊ := by
  rw [← natFloor_logb_eq_natLog_natFloor b (exp_nonneg t), logb, log_exp]

/-- For a natural base `b` and a real `c` with `1 < c ≤ b`, `Nat.log b n ≤ log n / log c`. -/
theorem natLog_le_log_div_log {b : ℕ} {c : ℝ} (hc : 1 < c) (hcb : c ≤ b) (n : ℕ) :
    (Nat.log b n : ℝ) ≤ log n / log c := by
  refine (natLog_le_logb n b).trans ?_
  rw [← log_div_log]
  exact div_le_div_of_nonneg_left (log_natCast_nonneg n) (log_pos hc)
    (log_le_log (zero_lt_one.trans hc) hcb)

/-- A finite product of affine functions of the base-`b` digit count with nonnegative
coefficients is bounded for `n ≥ b` by a constant times one factor of `log n` per index. -/
theorem exists_prod_natLog_add_one_mul_add_le_mul_log_pow {ι : Type*} [Fintype ι] {b : ℕ}
    (hb : 1 < b) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) :
    ∃ C : ℝ, ∀ n : ℕ, b ≤ n →
      (∏ i, (((Nat.log b n : ℝ) + 1) * a i + c i)) ≤ C * log n ^ Fintype.card ι := by
  refine ⟨∏ i, (2 * a i + c i) / log b, fun n hn ↦ ?_⟩
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hlog : 1 ≤ log n / log b :=
    (one_le_div (log_pos hb')).mpr (log_le_log (by positivity) (by exact_mod_cast hn))
  have hm := natLog_le_log_div_log hb' le_rfl n
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg (mul_nonneg (by positivity) (ha i))
    (hc i)) fun i _ ↦ ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add hm hlog) (ha i),
    mul_le_mul_of_nonneg_right hlog (hc i)]

/-- The dyadic profile-sum estimate for a family of real lengths: if every length
`ℓ i` is trapped dyadically from below by the profile `x` and bounded above by
`C`, then `∑ i, x i ≤ (card ι) * ⌈log₂ (2 * C)⌉`. -/
theorem sum_le_card_mul_ceil_logb_two_mul {ι : Type*} [Fintype ι] {ℓ : ι → ℝ} {C : ℝ} (x : ι → ℤ)
    (hx : ∀ i, (2 : ℝ) ^ (x i - 1) < ℓ i)
    (hv : ∀ i, ℓ i ≤ C) :
    ∑ i, x i ≤ (Fintype.card ι : ℤ) * ⌈Real.logb 2 (2 * C)⌉ := by
  have hxi : ∀ i, x i ≤ ⌈Real.logb 2 (2 * C)⌉ := by
    intro i
    have hC : 0 < C :=
      lt_of_lt_of_le (lt_trans (zpow_pos (by norm_num) _) (hx i)) (hv i)
    have htwo : (2 : ℝ) ^ (x i) = (2 : ℝ) ^ (x i - 1) * 2 := by
      conv_rhs => rw [zpow_sub_one₀ (show (2 : ℝ) ≠ 0 by norm_num)]
      rw [mul_assoc, inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num), mul_one]
    have hlt : (2 : ℝ) ^ (x i) < 2 * C := by
      rw [htwo, mul_comm (2 : ℝ) C]
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (hx i) (hv i)) (by norm_num)
    have hlt2 : (x i : ℝ) < Real.logb 2 (2 * C) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (mul_pos (by norm_num) hC),
        Real.rpow_intCast]
      exact hlt
    have hceil : (x i : ℝ) ≤ (⌈Real.logb 2 (2 * C)⌉ : ℝ) :=
      le_trans hlt2.le (Int.le_ceil _)
    exact_mod_cast hceil
  simpa [nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ x _ fun i _ ↦ hxi i

end Real
