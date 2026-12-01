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
The facts that do not involve numerators and denominators (the greedy unit fraction is at most
`r`, and the greedy denominators increase) are stated for a positive element of any linearly
ordered field with a floor function; the statements about `m` and `n` are for rational numbers.

## Main results

* `TauCeti.one_div_natCeil_inv_le`: `1 / ⌈x⁻¹⌉₊ ≤ x` for `x > 0` in a linearly ordered semifield
  with a floor function.
* `TauCeti.two_le_natCeil_inv_iff`: for `x > 0`, `2 ≤ ⌈x⁻¹⌉₊ ↔ x < 1`.
* `Rat.sub_one_div_natCeil_inv_eq`: `r - 1 / c = (m c - n) / (n c)`.
* `Rat.num_mul_natCeil_inv_sub_den_eq_emod`: the unreduced numerator `m c - n` is `(-n) % m`.
* `Rat.num_sub_one_div_natCeil_inv_lt`: the numerator of `r - 1 / c` is less than the numerator of
  `r`.
* `TauCeti.natCeil_inv_lt_natCeil_inv_sub`: for `x ≤ 1` with positive remainder, the next greedy
  denominator exceeds `⌈x⁻¹⌉₊`.

## References

* J. H. Chun, *Egyptian fractions, Sylvester's sequence, and the Erdős–Straus conjecture*,
  §1.4.1, for the decrease of the numerator.
* E. Errthum, *A division algorithm approach to p-adic Sylvester expansions*, arXiv:1508.01503,
  §3, Theorem 3.1, for the division step `n = m c - m'` with `0 ≤ m' < m`
  (`Rat.num_mul_natCeil_inv_sub_den_mem_Ico`, `Rat.num_mul_natCeil_inv_sub_den_eq_emod`).
-/

public section

namespace TauCeti

/-! ### The greedy unit fraction in an ordered field -/

section Semifield

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {x : K}

/-- The greedy unit fraction does not exceed `x`: `1 / ⌈x⁻¹⌉₊ ≤ x` for `x > 0`. -/
theorem one_div_natCeil_inv_le (hx : 0 < x) : 1 / (⌈x⁻¹⌉₊ : K) ≤ x := by
  have hc : (0 : K) < ⌈x⁻¹⌉₊ := Nat.cast_pos.2 (Nat.ceil_pos.2 (inv_pos.2 hx))
  rw [one_div_le hc hx, one_div]
  exact Nat.le_ceil x⁻¹

/-- For `x > 0`, the greedy denominator `⌈x⁻¹⌉₊` is at least `2` exactly when `x < 1`. -/
theorem two_le_natCeil_inv_iff (hx : 0 < x) : 2 ≤ ⌈x⁻¹⌉₊ ↔ x < 1 := by
  rw [Nat.succ_le_iff, Nat.lt_ceil, Nat.cast_one, one_lt_inv₀ hx]

end Semifield

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {x : K}

/-- The greedy remainder `x - 1 / ⌈x⁻¹⌉₊` is nonnegative for `x > 0`. -/
theorem sub_one_div_natCeil_inv_nonneg (hx : 0 < x) : 0 ≤ x - 1 / (⌈x⁻¹⌉₊ : K) :=
  sub_nonneg.2 (one_div_natCeil_inv_le hx)

/-- **The greedy denominators increase.** If `x ≤ 1` and the greedy remainder
`x - 1 / ⌈x⁻¹⌉₊` is positive, then its greedy denominator exceeds that of `x`. -/
theorem natCeil_inv_lt_natCeil_inv_sub (hx1 : x ≤ 1) (h : 0 < x - 1 / (⌈x⁻¹⌉₊ : K)) :
    ⌈x⁻¹⌉₊ < ⌈(x - 1 / (⌈x⁻¹⌉₊ : K))⁻¹⌉₊ := by
  have hx : 0 < x := by
    by_contra hx0
    exact hx0 (by simpa [Nat.ceil_eq_zero.2 (inv_nonpos.2 (not_lt.1 hx0))] using h)
  have hlt1 : x < 1 := by
    refine lt_of_le_of_ne hx1 fun h1 ↦ ?_
    simp [h1] at h
  -- With `c = ⌈x⁻¹⌉₊ ≥ 2`, the remainder is less than `1 / (c (c - 1))`, and `c ≤ c (c - 1)`.
  set c := ⌈x⁻¹⌉₊
  have hc2 : (2 : K) ≤ c := by exact_mod_cast (two_le_natCeil_inv_iff hx).2 hlt1
  have hcx : (c : K) - 1 < x⁻¹ := by
    have := Nat.ceil_lt_add_one (inv_nonneg.2 hx.le)
    linarith
  have hxlt : x < 1 / ((c : K) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    have := mul_lt_mul_of_pos_left hcx hx
    rwa [mul_inv_cancel₀ hx.ne'] at this
  have hrem : x - 1 / (c : K) < 1 / ((c : K) * (c - 1)) := by
    have hid : 1 / ((c : K) - 1) - 1 / c = 1 / (c * (c - 1)) := by
      have h1 : (c : K) ≠ 0 := by linarith
      have h2 : (c : K) - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  rw [Nat.lt_ceil]
  have hpos : (0 : K) < c * (c - 1) := mul_pos (by linarith) (by linarith)
  calc (c : K) ≤ c * (c - 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    _ < (x - 1 / (c : K))⁻¹ := by
        rw [lt_inv_comm₀ hpos h, ← one_div]
        exact hrem

end Field

end TauCeti

/-! ### Numerators and denominators of the greedy remainder of a rational number -/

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

/-- **The greedy remainder.** For `r = m / n > 0` in lowest terms and `c = ⌈r⁻¹⌉₊`,
`r - 1 / c = (m c - n) / (n c)`. -/
theorem sub_one_div_natCeil_inv_eq (hr : 0 < r) :
    r - 1 / (⌈r⁻¹⌉₊ : ℚ) =
      ((r.num * (⌈r⁻¹⌉₊ : ℤ) - r.den : ℤ) : ℚ) / ((r.den : ℚ) * ⌈r⁻¹⌉₊) := by
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
  have hc : (⌈r⁻¹⌉₊ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ceil_pos.2 (inv_pos.2 hr)).ne'
  nth_rewrite 1 [← Rat.num_div_den r]
  rw [div_sub_div _ _ hd hc, mul_one, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast]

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
    rw [sub_one_div_natCeil_inv_eq r hr, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  rcases h0.eq_or_lt with h0 | h0
  · rw [hx, ← h0]
    simpa using Rat.num_pos.2 hr
  · rw [← hx] at hdvd
    exact (Int.le_of_dvd h0 hdvd).trans_lt h1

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
