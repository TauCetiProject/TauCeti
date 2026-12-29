/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Algebra.Order.Floor.Div
public import TauCeti.Algebra.Ring.QInteger
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Interval
import TauCeti.Data.Nat.RoundUp

/-!
# Index arithmetic for finite-chain-ring exponents

A finite chain ring is a quotient `O_K/ϖ^n` of the ring of integers of a finite extension `K` of
`ℚ_p`, with ramification index `e` and `n ≥ 1`. Its additive group has exponent `p^j` for
`j = ⌈n/e⌉`. This file holds the elementary arithmetic of the indices in Antieau, Krause and
Nikolaus' computation of the K-groups of these rings.

The floor/ceiling indicator `epsilon` is the exponent indicator of AKN, proof of Proposition 2.18.
Its formula is `epsilon_apply`. The theorem `sum_epsilon_eq_mul_sub_one` sums it over
`1 ≤ j < i * n`, giving the total contribution `i * (n - 1)` to the finite-chain-ring exponent.
The same proof uses the integers `{j, n}`, here `weightDivisor n j`, which are the coefficients of
the differential on the divided monomials `z ^ j / ⌊j / n⌋!`.

The even-vanishing threshold `evenVanishingThreshold p e n`, written `B(p,e,n)`, is the rational
number of AKN, Theorem 5.2: they prove that `K_{2i-2}(O_K/ϖ^n)` vanishes for `i ≥ 2` with
`i - 1 ≥ B(p,e,n)`. That theorem is not formalized here. Since `j - n/e ∈ [0, 1)`, the
threshold is at most `p² [j]_p / (p - 1) = p² (p^j - 1) / (p - 1)²` (AKN, Remark 5.4), with
equality when `e ∣ n`; here `[j]_p` is the `p`-integer `TauCeti.QCrys.qInteger`.
When `n ≤ e`, the case of the rings `𝔽_q[z]/z^n` in AKN, Corollary 5.5, it is
`B(p,e,n) = p² n / ((p - 1) e)`, which tends to `0` as `e` grows.

## Main definitions

* `TauCeti.FiniteChainRing.epsilon`: the exponent indicator.
* `TauCeti.FiniteChainRing.weightDivisor`: the integer `{j, n}`, which is `n` if `n ∣ j` and `j`
  otherwise.
* `TauCeti.FiniteChainRing.evenVanishingThreshold`: the even-vanishing threshold `B(p,e,n)`.

## Main results

* `TauCeti.FiniteChainRing.sum_epsilon_eq_mul_sub_one`: the indicator sums to `i * (n - 1)`.
* `TauCeti.FiniteChainRing.factorial_mul_weightDivisor`:
  `⌊(j + 1) / n⌋! {j + 1, n} = (j + 1) ⌊j / n⌋!`.
* `TauCeti.FiniteChainRing.evenVanishingThreshold_le`: `B(p,e,n) ≤ p² [j]_p / (p - 1)`.
* `TauCeti.FiniteChainRing.evenVanishingThreshold_of_dvd`: equality holds when `e ∣ n`.
* `TauCeti.FiniteChainRing.evenVanishingThreshold_of_le`: `B(p,e,n) = p² n / ((p - 1) e)` for
  `n ≤ e`.

## References

* Benjamin Antieau, Achim Krause, Thomas Nikolaus, *On the K-theory of ℤ/p^n*, arXiv:2405.04329v1
  (2024), cited as AKN.
-/

public section

open Finset
open scoped Nat

namespace TauCeti.FiniteChainRing

/-- The exponent indicator: `1` when `j / n < j ⌈/⌉ n ≤ i`, and `0` otherwise. -/
def epsilon (n i j : ℕ) : ℕ :=
  if j / n < j ⌈/⌉ n ∧ j ⌈/⌉ n ≤ i then 1 else 0

/-- Evaluates the exponent indicator in terms of floor and ceiling division.
The low simp priority lets the bounded equations take precedence. -/
@[simp low] theorem epsilon_apply (n i j : ℕ) :
    epsilon n i j = if j / n < j ⌈/⌉ n ∧ j ⌈/⌉ n ≤ i then 1 else 0 := by
  rw [epsilon]

/-- Up to `i * n`, the exponent indicator is `0` on multiples of `n` and `1` elsewhere. -/
@[simp] theorem epsilon_eq_ite_of_le_mul {n i j : ℕ} (hj : j ≤ i * n) :
    epsilon n i j = if n ∣ j then 0 else 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hj₀ : j = 0 := by simpa only [Nat.mul_zero, Nat.le_zero] using hj
    simp [epsilon_apply, hj₀]
  have hceil : j ⌈/⌉ n ≤ i :=
    (ceilDiv_le_iff_le_mul hn).2 (by simpa only [Nat.mul_comm n i] using hj)
  simp only [epsilon_apply, hceil, and_true, Nat.div_lt_ceilDiv_iff, hn, true_and, ite_not]

/-- The exponent indicator vanishes above `i * n`. -/
@[simp] theorem epsilon_eq_zero_of_mul_lt {n i j : ℕ} (hj : i * n < j) : epsilon n i j = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [epsilon_apply]
  have hceil : ¬ j ⌈/⌉ n ≤ i := by
    rw [ceilDiv_le_iff_le_mul hn, Nat.mul_comm n i]
    exact Nat.not_le.mpr hj
  simp only [epsilon_apply, hceil, and_false, ite_false]

/-- The sum of the exponent indicator over `1 ≤ j < i * n` is `i * (n - 1)`. -/
theorem sum_epsilon_eq_mul_sub_one (n i : ℕ) :
    ∑ j ∈ Ioc 0 (i * n - 1), epsilon n i j = i * (n - 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsum : ∑ j ∈ Ioc 0 (i * n - 1), epsilon n i j =
      #((Ioc 0 (i * n - 1)).filter fun j ↦ ¬n ∣ j) := by
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_boole (R := ℕ) (fun j ↦ ¬n ∣ j) _)
    intro j hj
    have hj' : j ≤ i * n := (mem_Ioc.mp hj).2.trans (Nat.sub_le _ _)
    rw [epsilon_eq_ite_of_le_mul hj', ite_not]
  have hquot : (i * n - 1) / n = i - 1 := Nat.mul_sub_one_div hn
  have hcard := Nat.Ioc_filter_not_dvd_card_add_div (i * n - 1) n
  rw [hquot] at hcard
  rw [hsum, Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- The jump of the truncated difference `i - j / n` between `j` and `j + 1`, compared with that of
`i - 1 - j / n`, is the exponent indicator. -/
theorem epsilon_succ_add {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    epsilon n i (j + 1) + (i - 1 - j / n) = i - (j + 1) / n := by
  have hceil : (j + 1) ⌈/⌉ n = j / n + 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div, show j + 1 + n - 1 = j + n by omega, Nat.add_div_right j hn]
  rw [epsilon_apply, hceil, Nat.succ_div]
  split_ifs <;> omega

/-! ### The divisors `{j, n}` -/

/-- The integer `{j, n}` of AKN, proof of Proposition 2.18: it is `n` if `n` divides `j`, and `j`
otherwise. The derivative of the divided monomial `z ^ j / ⌊j / n⌋!` is `{j, n}` times the divided
monomial of degree `j - 1`. -/
def weightDivisor (n j : ℕ) : ℕ :=
  if n ∣ j then n else j

theorem weightDivisor_apply (n j : ℕ) : weightDivisor n j = if n ∣ j then n else j := by
  rw [weightDivisor]

@[simp]
theorem weightDivisor_of_dvd {n j : ℕ} (h : n ∣ j) : weightDivisor n j = n := by
  rw [weightDivisor_apply, ite_eq_left h]

@[simp]
theorem weightDivisor_of_not_dvd {n j : ℕ} (h : ¬n ∣ j) : weightDivisor n j = j := by
  rw [weightDivisor_apply, ite_eq_right h]

@[simp]
theorem weightDivisor_eq_zero_iff {n j : ℕ} : weightDivisor n j = 0 ↔ n = 0 ∧ j = 0 := by
  rw [weightDivisor_apply]
  split_ifs with h
  · exact ⟨fun hn ↦ ⟨hn, zero_dvd_iff.1 (hn ▸ h)⟩, And.left⟩
  · exact ⟨fun hj ↦ absurd (hj ▸ dvd_zero n) h, And.right⟩

/-- `{j + 1, n}` is `(j + 1) ⌊j / n⌋! / ⌊(j + 1) / n⌋!`. -/
theorem factorial_mul_weightDivisor (n j : ℕ) :
    ((j + 1) / n)! * weightDivisor n (j + 1) = (j + 1) * (j / n)! := by
  rw [weightDivisor_apply, Nat.succ_div]
  split_ifs with h
  · have h' : (j / n + 1) * n = j + 1 := by
      have := Nat.div_mul_cancel h
      rwa [Nat.succ_div, ite_eq_left h] at this
    rw [Nat.factorial_succ, mul_right_comm, h']
  · rw [add_zero, mul_comm]

/-! ### The even-vanishing threshold -/

/-- The even-vanishing threshold `B(p,e,n)` of a finite chain ring `O_K/ϖ^n` with residue
characteristic `p` and ramification index `e` (AKN, Theorem 5.2): with `j = ⌈n/e⌉` and the
`p`-integer `[j]_p = 1 + p + ⋯ + p^(j - 1)` (`TauCeti.QCrys.qInteger`), which is
`(p^j - 1)/(p - 1)` for `p ≠ 1`,
`B(p,e,n) = p/(p - 1) · (p [j]_p - p^j (j - n/e))`.
Antieau, Krause and Nikolaus prove that `K_{2i-2}(O_K/ϖ^n) = 0` for `i ≥ 2` with
`i - 1 ≥ B(p,e,n)`. For `ℤ/4` it is `B(2,1,2) = 12`. -/
def evenVanishingThreshold (p e n : ℕ) : ℚ :=
  p / (p - 1) *
    (p * QCrys.qInteger (p : ℚ) (n ⌈/⌉ e) - p ^ (n ⌈/⌉ e) * ((n ⌈/⌉ e : ℕ) - n / e))

/-- The defining formula of the even-vanishing threshold `B(p,e,n)`, with `j = n ⌈/⌉ e`. -/
theorem evenVanishingThreshold_def (p e n : ℕ) :
    evenVanishingThreshold p e n = p / (p - 1) *
      (p * QCrys.qInteger (p : ℚ) (n ⌈/⌉ e) - p ^ (n ⌈/⌉ e) * ((n ⌈/⌉ e : ℕ) - n / e)) :=
  (rfl)

/-- **The threshold bound** (AKN, Remark 5.4). With `j = ⌈n/e⌉`, the even-vanishing threshold is
at most `p² [j]_p / (p - 1)`, which is `p² (p^j - 1) / (p - 1)²` by
`TauCeti.QCrys.qInteger_mul_sub_one`. -/
theorem evenVanishingThreshold_le (p e n : ℕ) :
    evenVanishingThreshold p e n ≤ p ^ 2 * QCrys.qInteger (p : ℚ) (n ⌈/⌉ e) / (p - 1) := by
  have hj : (0 : ℚ) ≤ (n ⌈/⌉ e : ℕ) - n / e := (Nat.ceilDiv_sub_div_mem_Ico n e).1
  have hp : (0 : ℚ) ≤ p / (p - 1) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.2 (by exact_mod_cast hp))
  calc evenVanishingThreshold p e n
      ≤ p / (p - 1) * (p * QCrys.qInteger (p : ℚ) (n ⌈/⌉ e)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by positivity) hj)) hp
    _ = p ^ 2 * QCrys.qInteger (p : ℚ) (n ⌈/⌉ e) / (p - 1) := by ring

/-- When `e ∣ n`, so that `j = n / e`, the even-vanishing threshold attains the bound of
`evenVanishingThreshold_le`: `B(p,e,n) = p² [j]_p / (p - 1)`. For `ℤ/p^n` (`e = 1`) this is
`p² (p^n - 1) / (p - 1)²`. -/
theorem evenVanishingThreshold_of_dvd {p e n : ℕ} (h : e ∣ n) :
    evenVanishingThreshold p e n = p ^ 2 * QCrys.qInteger (p : ℚ) (n / e) / (p - 1) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · obtain rfl := Nat.eq_zero_of_zero_dvd h
    simp [evenVanishingThreshold_def]
  obtain ⟨ρ, rfl⟩ := h
  have hj : (e * ρ) ⌈/⌉ e = ρ := by simpa using Nat.ceilDiv_mul_sub_of_lt he ρ
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  rw [evenVanishingThreshold_def, hj, Nat.mul_div_cancel_left ρ he]
  simp only [Nat.cast_mul, mul_div_cancel_left₀ _ he', sub_self, mul_zero, sub_zero]
  ring

/-- **The threshold for `n ≤ e`.** When `n ≤ e`, so that `j = 1` (or `n = 0`), the
even-vanishing threshold is `B(p,e,n) = p² n / ((p - 1) e)`. This is the case of the rings
`𝔽_q[z]/z^n = O_K/ϖ^n` in AKN, Corollary 5.5, whose threshold tends to `0` as `e` grows. -/
theorem evenVanishingThreshold_of_le {p e n : ℕ} (h : n ≤ e) :
    evenVanishingThreshold p e n = p ^ 2 * n / ((p - 1) * e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [evenVanishingThreshold_def]
  have hj : n ⌈/⌉ e = 1 := (Nat.ceilDiv_eq_iff (by omega)).2 (by omega)
  have he : (e : ℚ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  rw [evenVanishingThreshold_def, hj, QCrys.qInteger_eq_sum, Finset.sum_range_one, pow_zero]
  rcases eq_or_ne p 1 with rfl | hp
  · simp
  have hp' : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp)
  field_simp
  ring

end TauCeti.FiniteChainRing
