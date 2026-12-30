/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Find

/-!
# Integer logarithms and rounding to powers

Appending a base-`b` digit `e < b` to a positive natural number `n` raises its integer logarithm
by one: `Nat.log b (b * n + e) = Nat.log b n + 1`. This complements Mathlib's `Nat.log_mul_base`,
which is the case `e = 0` with the factors in the other order. Repeatedly halving `n ≥ 1` reaches
a positive value below `K ≥ 2` within `log₂ n` steps, and dividing an element `α` of an ordered
floor semifield by `b` lowers `Nat.clog b ⌈α⌉₊` by one (`Nat.clog_ceil_div_base`).

## Main results

* `TauCeti.Nat.log_mul_add`: `Nat.log b (b * n + e) = Nat.log b n + 1` for `n ≠ 0` and `e < b`.
* `Nat.pow_clog_lt_mul_self`: rounding a positive natural number up to a power of `b > 1`
  increases it by a factor strictly less than `b`.
* `Nat.add_log_le_log_mul`: `Nat.log b m + Nat.log b n ≤ Nat.log b (m * n)` for `m, n ≠ 0`.
* `Nat.sum_map_log_le_log_prod`: the integer logarithms of the members of a list of positive
  natural numbers add up to at most the integer logarithm of their product.
* `Nat.log_pow_add`: `Nat.log b (b ^ k + i) = k` for `i < (b - 1) * b ^ k`.
* `Nat.exists_div_pow_two_lt`: for `n ≥ 1` and `K ≥ 2`, the first halving `n / 2 ^ J` below `K`
  is positive and has `J ≤ Nat.log 2 n`.
* `Nat.clog_ceil_div_base`: `Nat.clog b ⌈α / b⌉₊ = Nat.clog b ⌈α⌉₊ - 1` in any linearly ordered
  floor semifield.
-/

public section

namespace TauCeti.Nat

/-- Appending a base-`b` digit to a positive number raises its integer logarithm by one. -/
theorem log_mul_add {b n e : ℕ} (hb : 1 < b) (hn : n ≠ 0) (he : e < b) :
    Nat.log b (b * n + e) = Nat.log b n + 1 := by
  have hle : b ≤ b * n + e :=
    (Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hn)).trans (Nat.le_add_right _ _)
  rw [Nat.log_of_one_lt_of_le hb hle, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he]
  simp

end TauCeti.Nat

namespace Nat

/-- The smallest power of `b > 1` above a positive `n` is strictly less than `b * n`. -/
theorem pow_clog_lt_mul_self {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    b ^ clog b n < b * n := by
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.ne') with h | h
  · simp [← h, hb]
  have hp : 0 < clog b n := clog_pos hb h
  calc
    b ^ clog b n = b ^ (clog b n).pred * b := by
      rw [← Nat.pow_succ, Nat.succ_pred_eq_of_pos hp]
    _ < b * n := by
      simpa only [Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_right (pow_pred_clog_lt_self b h) (by omega : 0 < b)

/-- The integer logarithm of a product of positive numbers is at least the sum of their integer
logarithms. -/
theorem add_log_le_log_mul (b : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    log b m + log b n ≤ log b (m * n) := by
  rcases le_or_gt b 1 with hb | hb
  · simp [log_of_left_le_one hb]
  exact le_log_of_pow_le hb (Nat.pow_add b _ _ ▸ Nat.mul_le_mul (pow_log_le_self b hm)
    (pow_log_le_self b hn))

/-- The integer logarithms of the members of a list of positive numbers add up to at most the
integer logarithm of their product. -/
theorem sum_map_log_le_log_prod (b : ℕ) {l : List ℕ} (hl : 0 ∉ l) :
    (l.map (log b)).sum ≤ log b l.prod := by
  induction l with
  | nil => simp
  | cons n l ih =>
    simp only [List.mem_cons, not_or] at hl
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (Nat.add_le_add_left (ih hl.2) _).trans <| add_log_le_log_mul b (Ne.symm hl.1)
      (List.prod_ne_zero hl.2)

/-- The first integer halving of `n` that goes below `K` stays positive and occurs in at most
`log₂ n` steps, provided `n ≥ 1` and `K ≥ 2`. -/
theorem exists_div_pow_two_lt {n K : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K) :
    ∃ J : ℕ, J ≤ log 2 n ∧ (∀ j < J, K ≤ n / 2 ^ j) ∧ 1 ≤ n / 2 ^ J ∧ n / 2 ^ J < K := by
  have hpow := pow_log_le_self 2 (by omega : n ≠ 0)
  have hlast : n / 2 ^ log 2 n < K := by
    apply (div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    calc
      n < 2 ^ (log 2 n + 1) := lt_pow_succ_log_self (by decide) n
      _ ≤ K * 2 ^ log 2 n := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hK
  have hex : ∃ J : ℕ, n / 2 ^ J < K := ⟨log 2 n, hlast⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hlast, fun j hj ↦ ?_, ?_, Nat.find_spec hex⟩
  · exact le_of_not_gt (Nat.find_min hex hj)
  · apply (le_div_iff_mul_le (Nat.two_pow_pos _)).2
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.find_min' hex hlast)).trans hpow

/-- Adding to `b ^ k` a number below `(b - 1) * b ^ k` stays below `b ^ (k + 1)`, so it keeps
the integer logarithm in base `b` equal to `k`. -/
theorem log_pow_add {b k i : ℕ} (hi : i < (b - 1) * b ^ k) : Nat.log b (b ^ k + i) = k := by
  refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) ?_
  rcases b with _ | b
  · simp at hi
  rw [Nat.add_sub_cancel] at hi
  rw [Nat.pow_succ, Nat.mul_add_one, Nat.mul_comm]
  omega

/-- Dividing by a base `b` lowers `Nat.clog b ⌈α⌉₊` by one (with natural subtraction):
`Nat.clog b ⌈α / b⌉₊ = Nat.clog b ⌈α⌉₊ - 1`. -/
theorem clog_ceil_div_base {K : Type*} [Semifield K] [LinearOrder K] [IsOrderedRing K]
    [FloorSemiring K] (b : ℕ) (α : K) :
    clog b ⌈α / b⌉₊ = clog b ⌈α⌉₊ - 1 := by
  rcases le_or_gt b 1 with hb | hb
  · simp [clog_of_left_le_one hb]
  have hb0 : (0 : K) < b := (zero_lt_one (α := K)).trans_le (by exact_mod_cast hb.le)
  have hbi : (0 : K) ≤ (b : K)⁻¹ := by
    rcases le_or_gt (0 : K) (b : K)⁻¹ with h | h
    · exact h
    · exfalso
      have h1 : (1 : K) ≤ 0 := by
        simpa [mul_inv_cancel₀ hb0.ne'] using mul_le_mul_of_nonneg_left h.le hb0.le
      exact not_le_of_gt (zero_lt_one (α := K)) h1
  have hdiv (c : K) : α / b ≤ c ↔ α ≤ c * b := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [div_mul_cancel₀ _ hb0.ne'] using mul_le_mul_of_nonneg_right h hb0.le
    · simpa [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hb0.ne'] using
        mul_le_mul_of_nonneg_right h hbi
  rcases le_or_gt α 1 with hα | hα
  · have h1 : ⌈α⌉₊ ≤ 1 := ceil_le.2 (by simpa using hα)
    have h2 : ⌈α / b⌉₊ ≤ 1 := ceil_le.2 (by
      rw [hdiv, cast_one, one_mul]
      exact hα.trans (by exact_mod_cast hb.le))
    simp [clog_of_right_le_one h1, clog_of_right_le_one h2]
  have hle (k : ℕ) : clog b ⌈α⌉₊ ≤ k + 1 ↔ clog b ⌈α / b⌉₊ ≤ k := by
    rw [clog_le_iff_le_pow hb, clog_le_iff_le_pow hb, ceil_le, ceil_le, hdiv]
    norm_cast
  have hpos : 0 < clog b ⌈α⌉₊ := clog_pos hb (lt_ceil.2 (by simpa using hα))
  have hge : clog b ⌈α⌉₊ ≤ clog b ⌈α / b⌉₊ + 1 := (hle _).2 le_rfl
  have hle' : clog b ⌈α / b⌉₊ ≤ clog b ⌈α⌉₊ - 1 := (hle _).1 (by omega)
  omega

end Nat
