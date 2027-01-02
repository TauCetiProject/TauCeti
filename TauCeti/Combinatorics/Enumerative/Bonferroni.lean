/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Indicator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bonferroni's inequalities for the subsets of a finite set

For a finite set `B`, the alternating sum `∑_{G ⊆ B} (-1) ^ |G|` is the indicator of `B = ∅`.
Truncating it to the subsets with at most `m` elements gives `(-1) ^ m * choose (|B| - 1) m` when
`B` is nonempty. Hence the truncations at odd size are lower bounds for the indicator and the
truncations at even size are upper bounds, and the even truncations are nonnegative. These are the
brackets used by Brun's sieve: with `B` the set of sifting conditions satisfied by an element,
they replace the exact inclusion–exclusion count by a sum over few conditions at a time.

For an arbitrary target cardinality `j`, the product of two binomial coefficients counts
the choices of a marked `j`-set inside the truncation. The resulting bounds also give a
one-term error estimate for the falling-factorial expansion of a singleton indicator.

## Main results

* `Finset.sum_powerset_filter_card_le_neg_one_pow`: for nonempty `B`,
  `∑_{G ⊆ B, |G| ≤ m} (-1) ^ |G| = (-1) ^ m * choose (|B| - 1) m`.
* `Finset.sum_powerset_filter_card_le_two_mul_add_one_le`: the odd truncation is at most the
  indicator of `B = ∅`.
* `Finset.le_sum_powerset_filter_card_le_two_mul`: the even truncation is at least the indicator
  of `B = ∅`.
* `Finset.sum_powerset_filter_card_le_two_mul_nonneg`: the even truncation is nonnegative.

## References

* L. Bary-Soroker, D. Koukoulopoulos, G. Kozma, *Irreducibility of random polynomials: general
  measures*, Invent. Math. 233 (2023), §8, (8.1)–(8.3).
-/

public section

namespace Finset

variable {α : Type*} {B : Finset α}

/-- **The truncated alternating sum over subsets.** For a nonempty finite set `B`, the sum of
`(-1) ^ |G|` over the subsets `G ⊆ B` with at most `m` elements is
`(-1) ^ m * choose (|B| - 1) m`. -/
theorem sum_powerset_filter_card_le_neg_one_pow (hB : B.Nonempty) (m : ℕ) :
    ∑ G ∈ B.powerset with #G ≤ m, (-1 : ℤ) ^ #G = (-1) ^ m * (#B - 1).choose m := by
  obtain ⟨n, hn⟩ : ∃ n, #B = n + 1 := Nat.exists_eq_succ_of_ne_zero hB.card_pos.ne'
  have hterm (k : ℕ) (hk : k ∈ range (n + 1 + 1 + (m + 1))) (hk' : k ∉ range (n + 1 + 1)) :
      (n + 1).choose k • (if k ≤ m then (-1 : ℤ) ^ k else 0) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.not.1 hk'; omega), zero_nsmul]
  have hterm' (k : ℕ) (hk : k ∈ range (n + 1 + 1 + (m + 1))) (hk' : k ∉ range (m + 1)) :
      (n + 1).choose k • (if k ≤ m then (-1 : ℤ) ^ k else 0) = 0 := by
    rw [ite_eq_right (by have := mem_range.not.1 hk'; omega), nsmul_zero]
  rw [sum_filter, sum_powerset_apply_card fun k ↦ if k ≤ m then (-1 : ℤ) ^ k else 0, hn,
    Nat.add_sub_cancel, ← Int.alternating_sum_range_choose_eq_choose,
    sum_subset (range_subset_range.2 (Nat.le_add_right _ (m + 1))) hterm,
    ← sum_subset (range_subset_range.2 (Nat.le_add_left (m + 1) (n + 1 + 1))) hterm']
  refine sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hk)), nsmul_eq_mul, mul_comm]

/-- The truncation at size `0` of the alternating sum over subsets is `1`: only `G = ∅`
contributes. -/
theorem sum_powerset_filter_card_le_zero (B : Finset α) :
    ∑ G ∈ B.powerset with #G ≤ 0, (-1 : ℤ) ^ #G = 1 := by
  rw [sum_eq_single ∅]
  · simp
  · intro G hG hne
    exact absurd (card_eq_zero.1 (Nat.le_zero.1 (mem_filter.1 hG).2)) hne
  · intro h
    exact absurd (mem_filter.2 ⟨empty_mem_powerset B, by simp⟩) h

/-- Every truncation of the alternating sum over the subsets of the empty set is `1`. -/
theorem sum_powerset_empty_filter_card_le (m : ℕ) :
    ∑ G ∈ (∅ : Finset α).powerset with #G ≤ m, (-1 : ℤ) ^ #G = 1 := by
  rw [powerset_empty, filter_true_of_mem fun G hG ↦ by rw [mem_singleton.1 hG]; simp,
    sum_singleton, card_empty, pow_zero]

/-- For a nonempty `B`, the truncation of the alternating sum at an odd size is nonpositive. -/
theorem sum_powerset_filter_card_le_two_mul_add_one_nonpos (hB : B.Nonempty) (v : ℕ) :
    ∑ G ∈ B.powerset with #G ≤ 2 * v + 1, (-1 : ℤ) ^ #G ≤ 0 := by
  rw [sum_powerset_filter_card_le_neg_one_pow hB, (odd_two_mul_add_one v).neg_one_pow]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Int.natCast_nonneg _)

/-- **The upper Bonferroni bracket is nonnegative.** The truncation of the alternating sum over
subsets at an even size is nonnegative, for every finite set. -/
theorem sum_powerset_filter_card_le_two_mul_nonneg (B : Finset α) (v : ℕ) :
    0 ≤ ∑ G ∈ B.powerset with #G ≤ 2 * v, (-1 : ℤ) ^ #G := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [sum_powerset_empty_filter_card_le]
    exact zero_le_one
  · rw [sum_powerset_filter_card_le_neg_one_pow hB, (even_two_mul v).neg_one_pow, one_mul]
    exact Int.natCast_nonneg _

variable [DecidableEq α]

/-- **The lower Bonferroni bracket.** The truncation of the alternating sum over subsets at an
odd size is at most the indicator of `B = ∅`. -/
theorem sum_powerset_filter_card_le_two_mul_add_one_le (B : Finset α) (v : ℕ) :
    ∑ G ∈ B.powerset with #G ≤ 2 * v + 1, (-1 : ℤ) ^ #G ≤ if B = ∅ then 1 else 0 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [sum_powerset_empty_filter_card_le, ite_eq_left rfl]
  · rw [ite_eq_right hB.ne_empty]
    exact sum_powerset_filter_card_le_two_mul_add_one_nonpos hB v

/-- **The upper Bonferroni bracket.** The truncation of the alternating sum over subsets at an
even size is at least the indicator of `B = ∅`. -/
theorem le_sum_powerset_filter_card_le_two_mul (B : Finset α) (v : ℕ) :
    (if B = ∅ then 1 else 0) ≤ ∑ G ∈ B.powerset with #G ≤ 2 * v, (-1 : ℤ) ^ #G := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [sum_powerset_empty_filter_card_le, ite_eq_left rfl]
  · rw [ite_eq_right hB.ne_empty]
    exact sum_powerset_filter_card_le_two_mul_nonneg B v

/-! ### Examples -/

/-- For a two-element set the brackets at sizes `1` and `2` are `1 - 2 = -1 ≤ 0` and
`1 - 2 + 1 = 0`. -/
example : ∑ G ∈ ({0, 1} : Finset ℕ).powerset with #G ≤ 1, (-1 : ℤ) ^ #G = -1 ∧
    ∑ G ∈ ({0, 1} : Finset ℕ).powerset with #G ≤ 2, (-1 : ℤ) ^ #G = 0 := by
  constructor <;> decide

end Finset

open scoped Nat

namespace TauCeti

/-! ### Pointwise Bonferroni identities and inequalities -/

/-- Rewriting `(x)_{j+t} / (j! t!)` as `C(j + t, j) * C(x, j + t)` in `ℝ`. -/
private theorem descFactorial_div_factorial_mul_factorial (x j t : ℕ) :
    (x.descFactorial (j + t) : ℝ) / ((j ! : ℝ) * (t ! : ℝ)) =
      (((j + t).choose j * x.choose (j + t) : ℕ) : ℝ) := by
  have h1 : (j + t).choose j * j ! * t ! = (j + t)! := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j t)
  have h2 : x.descFactorial (j + t) = (j + t).choose j * x.choose (j + t) * (j ! * t !) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, ← h1]
    ring
  rw [div_eq_iff (by positivity)]
  exact_mod_cast h2

/-- **Truncated alternating binomial identity for `1_{x = j}`.** For all `x, j, m : ℕ`, the
truncated inclusion–exclusion sum equals `1` at `x = j`, `0` for `x < j`, and
`(-1) ^ m * C(x, j) * C(x - j - 1, m)` for `x > j`. -/
theorem sum_neg_one_pow_mul_choose_mul_choose_eq (x j m : ℕ) :
    ∑ t ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) =
      if x = j then 1
      else if j < x then (-1 : ℤ) ^ m * (x.choose j : ℤ) * ((x - j - 1).choose m : ℤ)
      else 0 := by
  have hterm (t : ℕ) :
      (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) =
        (x.choose j : ℤ) * ((-1 : ℤ) ^ t * ((x - j).choose t : ℤ)) := by
    have hnat : (j + t).choose j * x.choose (j + t) = x.choose j * (x - j).choose t := by
      simpa [Nat.mul_comm, Nat.add_sub_cancel_left] using
        Nat.choose_mul (n := x) (k := j + t) (s := j) (Nat.le_add_right j t)
    have hcast :
        ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) =
          (x.choose j : ℤ) * ((x - j).choose t : ℤ) := by exact_mod_cast hnat
    linear_combination (-1 : ℤ) ^ t * hcast
  simp_rw [hterm, ← Finset.mul_sum]
  rcases lt_trichotomy x j with hlt | rfl | hgt
  · simp [Nat.choose_eq_zero_of_lt hlt, hlt.ne, not_lt.mpr hlt.le]
  · simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ht)]
    · exact fun h0 => absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
  · rw [ite_eq_right hgt.ne', ite_eq_left hgt]
    conv_lhs => rw [show x - j = (x - j - 1) + 1 by omega]
    rw [Int.alternating_sum_range_choose_eq_choose]
    ring

/-- **Pointwise lower Bonferroni inequality (`Nat.choose` form).** Truncating the alternating
inclusion–exclusion sum at an odd order `2 * L + 1` gives a lower bound for `1_{x = j}`. -/
theorem sum_neg_one_pow_mul_choose_mul_choose_le_ite (x j L : ℕ) :
    ∑ t ∈ Finset.range (2 * L + 2),
        (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) ≤
      if x = j then 1 else 0 := by
  rw [sum_neg_one_pow_mul_choose_mul_choose_eq x j (2 * L + 1)]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [(odd_two_mul_add_one L).neg_one_pow]
    have hnonneg : (0 : ℤ) ≤ (x.choose j : ℤ) * ((x - j - 1).choose (2 * L + 1) : ℤ) := by
      positivity
    linarith
  · exact le_rfl

/-- **Pointwise upper Bonferroni inequality (`Nat.choose` form).** Truncating the alternating
inclusion–exclusion sum at an even order `2 * L` gives an upper bound for `1_{x = j}`. -/
theorem ite_le_sum_neg_one_pow_mul_choose_mul_choose (x j L : ℕ) :
    (if x = j then 1 else 0) ≤
      ∑ t ∈ Finset.range (2 * L + 1),
        (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) := by
  rw [sum_neg_one_pow_mul_choose_mul_choose_eq x j (2 * L)]
  split_ifs with h1 h2
  · exact le_rfl
  · rw [(even_two_mul L).neg_one_pow]
    positivity
  · exact le_rfl

/-- Relating the real descending-factorial Bonferroni sum to the integer binomial sum. -/
private theorem sum_descFactorial_div_eq_intCast (x j n : ℕ) :
    ∑ t ∈ Finset.range n,
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ) =
      ((∑ t ∈ Finset.range n,
          (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) : ℤ) : ℝ) := by
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, descFactorial_div_factorial_mul_factorial]
  push_cast
  ring

/-- **Pointwise lower Bonferroni inequality (descending-factorial form).** -/
theorem sum_neg_one_pow_descFactorial_div_le_indicator (x j L : ℕ) :
    ∑ t ∈ Finset.range (2 * L + 2),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ) ≤
      Set.indicator {j} (fun _ => (1 : ℝ)) x := by
  rw [sum_descFactorial_div_eq_intCast]
  have hcast :
      ((∑ t ∈ Finset.range (2 * L + 2),
          (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) : ℤ) : ℝ) ≤
        ((if x = j then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast sum_neg_one_pow_mul_choose_mul_choose_le_ite x j L
  refine hcast.trans_eq ?_
  by_cases hx : x = j <;> simp [Set.indicator, hx]

/-- **Pointwise upper Bonferroni inequality (descending-factorial form).** -/
theorem indicator_le_sum_neg_one_pow_descFactorial_div (x j L : ℕ) :
    Set.indicator {j} (fun _ => (1 : ℝ)) x ≤
      ∑ t ∈ Finset.range (2 * L + 1),
        ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ) := by
  rw [sum_descFactorial_div_eq_intCast]
  have hcast :
      ((if x = j then (1 : ℤ) else 0) : ℝ) ≤
        ((∑ t ∈ Finset.range (2 * L + 1),
          (-1 : ℤ) ^ t * ((j + t).choose j : ℤ) * (x.choose (j + t) : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast ite_le_sum_neg_one_pow_mul_choose_mul_choose x j L
  refine le_trans ?_ hcast
  by_cases hx : x = j <;> simp [Set.indicator, hx]

/-- **Pointwise Bonferroni remainder bound.** The error of truncating the descending-factorial
inclusion–exclusion expansion of `1_{x = j}` at order `m` is at most
`(x)_{j + m + 1} / (j! (m + 1)!)`. -/
theorem abs_indicator_sub_sum_neg_one_pow_descFactorial_div_le (x j m : ℕ) :
    |Set.indicator {j} (fun _ => (1 : ℝ)) x -
        ∑ t ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)| ≤
      (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (x.descFactorial (j + m + 1) : ℝ) := by
  have hnonneg :
      0 ≤ (1 / ((j ! : ℝ) * ((m + 1)! : ℝ))) * (x.descFactorial (j + m + 1) : ℝ) := by
    positivity
  rcases Nat.even_or_odd m with ⟨L, rfl⟩ | ⟨L, rfl⟩
  · have hup := indicator_le_sum_neg_one_pow_descFactorial_div x j L
    have hlo := sum_neg_one_pow_descFactorial_div_le_indicator x j L
    rw [show L + L = 2 * L by omega] at *
    rw [Finset.sum_range_succ, (odd_two_mul_add_one L).neg_one_pow, ← Nat.add_assoc] at hlo
    rw [abs_le]
    have hneg :
        ((-1 : ℝ) / ((j ! : ℝ) * ((2 * L + 1)! : ℝ))) * (x.descFactorial (j + 2 * L + 1) : ℝ) =
          -((1 / ((j ! : ℝ) * ((2 * L + 1)! : ℝ))) * (x.descFactorial (j + 2 * L + 1) : ℝ)) := by
      ring
    constructor <;> linarith
  · have hlo := sum_neg_one_pow_descFactorial_div_le_indicator x j L
    have hup := indicator_le_sum_neg_one_pow_descFactorial_div x j (L + 1)
    have hpow : (-1 : ℝ) ^ (2 * L + 2) = 1 := by
      simpa only [mul_add, mul_one] using (even_two_mul (L + 1)).neg_one_pow (α := ℝ)
    have hlast :
        ∑ t ∈ Finset.range (2 * (L + 1) + 1),
            ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ) =
          (∑ t ∈ Finset.range (2 * L + 2),
            ((-1 : ℝ) ^ t / ((j ! : ℝ) * (t ! : ℝ))) * (x.descFactorial (j + t) : ℝ)) +
            (1 / ((j ! : ℝ) * ((2 * L + 2)! : ℝ))) *
              (x.descFactorial (j + (2 * L + 1) + 1) : ℝ) := by
      rw [mul_add, mul_one, Finset.sum_range_succ, hpow, Nat.add_assoc j (2 * L + 1) 1]
    rw [hlast] at hup
    rw [abs_le]
    constructor <;> linarith

end TauCeti
