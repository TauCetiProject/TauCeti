/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The greedy step for Egyptian fractions

For a positive rational number `r = m / n` in lowest terms, the largest unit fraction not
exceeding `r` is `1 / c` with `c = ⌈1 / r⌉ = ⌈n / m⌉`. Subtracting it leaves

`r - 1 / c = (m c - n) / (n c)`, with `m c - n = (-n) mod m`, so that `0 ≤ m c - n < m`.

Hence the numerator of the remainder is smaller than `m`, which is why the greedy algorithm of
Fibonacci and Sylvester terminates. If `r ≤ 1` and the remainder is not `0`, the next greedy
denominator is larger than `c`, because `r - 1 / c < 1 / (c (c - 1))`.

The statements are in terms of `⌈r⁻¹⌉₊`; no separate name is given to the greedy denominator.

## Main results

* `Rat.one_div_natCeil_inv_le`: `1 / ⌈r⁻¹⌉₊ ≤ r` for `r > 0`.
* `Rat.sub_one_div_natCeil_inv_eq`: `r - 1 / c = (m c - n) / (n c)`.
* `Rat.num_mul_natCeil_inv_sub_den_eq_emod`: the unreduced numerator `m c - n` is `(-n) % m`.
* `Rat.num_sub_one_div_natCeil_inv_lt`: the numerator of `r - 1 / c` is less than the numerator of
  `r`.
* `Rat.natCeil_inv_lt_natCeil_inv_sub`: for `r ≤ 1` with positive remainder, the next greedy
  denominator exceeds `c`.

## References

* J. H. Chun, *Egyptian fractions, Sylvester's sequence, and the Erdős–Straus conjecture*,
  §1.4.1.
-/

public section

namespace Rat

variable (r : ℚ)

/-- For `r > 0`, the integer `m c - n`, with `r = m / n` in lowest terms and `c = ⌈r⁻¹⌉₊`, lies in
`[0, m)`. -/
theorem num_mul_natCeil_inv_sub_den_mem_Ico (hr : 0 < r) :
    r.num * (⌈r⁻¹⌉₊ : ℤ) - r.den ∈ Set.Ico 0 r.num := by
  have hnum : (0 : ℚ) < r.num := by exact_mod_cast Rat.num_pos.2 hr
  have hinv : r⁻¹ = (r.den : ℚ) / r.num := by
    nth_rewrite 1 [← Rat.num_div_den r]
    rw [inv_div]
  have h1 : (r.den : ℚ) / r.num ≤ ⌈r⁻¹⌉₊ := hinv ▸ Nat.le_ceil r⁻¹
  have h2 : ((⌈r⁻¹⌉₊ : ℕ) : ℚ) < (r.den : ℚ) / r.num + 1 :=
    hinv ▸ Nat.ceil_lt_add_one (inv_nonneg.2 hr.le)
  rw [div_le_iff₀ hnum] at h1
  have h2' : ((⌈r⁻¹⌉₊ : ℕ) : ℚ) * r.num < r.den + r.num := by
    have h := mul_lt_mul_of_pos_right h2 hnum
    rwa [add_mul, div_mul_cancel₀ _ hnum.ne', one_mul] at h
  refine ⟨?_, ?_⟩
  · have : (r.den : ℚ) ≤ r.num * (⌈r⁻¹⌉₊ : ℤ) := by
      push_cast
      linarith
    exact sub_nonneg.2 (by exact_mod_cast this)
  · have : (r.num : ℚ) * (⌈r⁻¹⌉₊ : ℤ) - r.den < r.num := by
      push_cast
      linarith
    exact_mod_cast this

/-- The greedy unit fraction does not exceed `r`: `1 / ⌈r⁻¹⌉₊ ≤ r` for `r > 0`. -/
theorem one_div_natCeil_inv_le (hr : 0 < r) : 1 / (⌈r⁻¹⌉₊ : ℚ) ≤ r := by
  have hc : (0 : ℚ) < ⌈r⁻¹⌉₊ := Nat.cast_pos.2 (Nat.ceil_pos.2 (inv_pos.2 hr))
  rw [one_div_le hc hr, one_div]
  exact Nat.le_ceil r⁻¹

/-- **The greedy remainder.** For `r = m / n > 0` in lowest terms and `c = ⌈r⁻¹⌉₊`,
`r - 1 / c = (m c - n) / (n c)`. -/
theorem sub_one_div_natCeil_inv_eq (hr : 0 < r) :
    r - 1 / (⌈r⁻¹⌉₊ : ℚ) =
      ((r.num * (⌈r⁻¹⌉₊ : ℤ) - r.den : ℤ) : ℚ) / ((r.den : ℚ) * ⌈r⁻¹⌉₊) := by
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
  nth_rewrite 1 [← Rat.num_div_den r]
  push_cast
  field_simp

/-- The numerator `m c - n` of the unreduced expression `(m c - n) / (n c)` of the greedy remainder
is the residue of `-n` modulo `m`. -/
theorem num_mul_natCeil_inv_sub_den_eq_emod (hr : 0 < r) :
    r.num * (⌈r⁻¹⌉₊ : ℤ) - r.den = (-(r.den : ℤ)) % r.num := by
  obtain ⟨h0, h1⟩ := num_mul_natCeil_inv_sub_den_mem_Ico r hr
  rw [← Int.emod_eq_of_lt h0 h1, sub_eq_neg_add, Int.add_mul_emod_self_left]

/-- **The greedy step decreases the numerator.** For `r > 0`, the numerator of
`r - 1 / ⌈r⁻¹⌉₊` is less than the numerator of `r`. -/
theorem num_sub_one_div_natCeil_inv_lt (hr : 0 < r) :
    (r - 1 / (⌈r⁻¹⌉₊ : ℚ)).num < r.num := by
  obtain ⟨h0, h1⟩ := num_mul_natCeil_inv_sub_den_mem_Ico r hr
  have hb : ((r.den : ℤ) * (⌈r⁻¹⌉₊ : ℤ)) ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.2 r.den_ne_zero)
      (Int.natCast_ne_zero.2 (Nat.ceil_pos.2 (inv_pos.2 hr)).ne')
  have hdvd := Rat.num_dvd (r.num * (⌈r⁻¹⌉₊ : ℤ) - r.den) hb
  rw [Rat.divInt_eq_div] at hdvd
  have hx : r - 1 / (⌈r⁻¹⌉₊ : ℚ) =
      ((r.num * (⌈r⁻¹⌉₊ : ℤ) - r.den : ℤ) : ℚ) / (((r.den : ℤ) * (⌈r⁻¹⌉₊ : ℤ) : ℤ) : ℚ) := by
    rw [sub_one_div_natCeil_inv_eq r hr]
    push_cast
    rfl
  rcases h0.eq_or_lt with h0 | h0
  · rw [hx, ← h0, Int.cast_zero, zero_div, Rat.num_zero]
    exact Rat.num_pos.2 hr
  · rw [← hx] at hdvd
    exact (Int.le_of_dvd h0 hdvd).trans_lt h1

/-- The greedy remainder is nonnegative. -/
theorem sub_one_div_natCeil_inv_nonneg (hr : 0 < r) : 0 ≤ r - 1 / (⌈r⁻¹⌉₊ : ℚ) :=
  sub_nonneg.2 (one_div_natCeil_inv_le r hr)

/-- For `r > 0`, the greedy denominator `⌈r⁻¹⌉₊` is at least `2` exactly when `r < 1`. -/
theorem two_le_natCeil_inv_iff (hr : 0 < r) : 2 ≤ ⌈r⁻¹⌉₊ ↔ r < 1 := by
  rw [Nat.succ_le_iff, Nat.lt_ceil, Nat.cast_one, one_lt_inv₀ hr]

/-- **The greedy denominators increase.** If `r ≤ 1` and the greedy remainder
`r - 1 / ⌈r⁻¹⌉₊` is positive, then its greedy denominator exceeds that of `r`. -/
theorem natCeil_inv_lt_natCeil_inv_sub (hr1 : r ≤ 1) (h : 0 < r - 1 / (⌈r⁻¹⌉₊ : ℚ)) :
    ⌈r⁻¹⌉₊ < ⌈(r - 1 / (⌈r⁻¹⌉₊ : ℚ))⁻¹⌉₊ := by
  have hr : 0 < r := by
    by_contra hr0
    rw [Nat.ceil_eq_zero.2 (inv_nonpos.2 (not_lt.1 hr0)), Nat.cast_zero, div_zero,
      sub_zero] at h
    exact hr0 h
  have hlt1 : r < 1 := by
    refine lt_of_le_of_ne hr1 fun h1 ↦ ?_
    rw [h1, inv_one, Nat.ceil_one, Nat.cast_one, div_one, sub_self] at h
    exact lt_irrefl _ h
  -- With `c = ⌈r⁻¹⌉₊ ≥ 2`, the remainder is less than `1 / (c (c - 1))`, and `c ≤ c (c - 1)`.
  set c := ⌈r⁻¹⌉₊
  have hc2 : (2 : ℚ) ≤ c := by exact_mod_cast (two_le_natCeil_inv_iff r hr).2 hlt1
  have hcr : (c : ℚ) - 1 < r⁻¹ := by
    have := Nat.ceil_lt_add_one (inv_nonneg.2 hr.le)
    linarith
  have hrlt : r < 1 / ((c : ℚ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    have := mul_lt_mul_of_pos_left hcr hr
    rwa [mul_inv_cancel₀ hr.ne'] at this
  have hx : r - 1 / (c : ℚ) < 1 / ((c : ℚ) * (c - 1)) := by
    have hid : 1 / ((c : ℚ) - 1) - 1 / c = 1 / (c * (c - 1)) := by
      have h1 : (c : ℚ) ≠ 0 := by linarith
      have h2 : (c : ℚ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  rw [Nat.lt_ceil]
  have hpos : (0 : ℚ) < c * (c - 1) := mul_pos (by linarith) (by linarith)
  calc (c : ℚ) ≤ c * (c - 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    _ < (r - 1 / (c : ℚ))⁻¹ := by
        rw [lt_inv_comm₀ hpos h, ← one_div]
        exact hx

/-! ### Examples -/

/-- For `r = 5 / 31` the greedy denominator is `7` and the remainder is `4 / 217`, of numerator
`4 < 5`. -/
example : ⌈((5 : ℚ) / 31)⁻¹⌉₊ = 7 ∧ (5 : ℚ) / 31 - 1 / 7 = 4 / 217 := by
  refine ⟨?_, by norm_num⟩
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- For `r = 2 / (2 k + 1)` the greedy denominator is `k + 1` and the remainder is the unit
fraction `1 / ((k + 1) (2 k + 1))`. -/
example (k : ℕ) : ⌈((2 : ℚ) / (2 * k + 1))⁻¹⌉₊ = k + 1 ∧
    (2 : ℚ) / (2 * k + 1) - 1 / (k + 1) = 1 / ((k + 1) * (2 * k + 1)) := by
  have h1 : (2 : ℚ) * k + 1 ≠ 0 := by positivity
  have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
  refine ⟨?_, by field_simp; ring⟩
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k), inv_div]
  push_cast
  constructor
  · rw [lt_div_iff₀ two_pos]
    linarith
  · rw [div_le_iff₀ two_pos]
    linarith

end Rat
