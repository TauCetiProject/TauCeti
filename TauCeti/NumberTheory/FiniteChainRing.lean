/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Algebra.Order.Floor.Div
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Data.Nat.Interval
import TauCeti.Data.Nat.RoundUp

/-!
# Index arithmetic for finite-chain-ring exponents

The floor/ceiling indicator `epsilon` is the exponent indicator from Antieau–Krause–Nikolaus
(arXiv:2405.04329v1). Its formula is `epsilon_apply`. The theorem `sum_epsilon_eq_mul_sub_one`
sums it over `1 ≤ j < i * n`, giving the total contribution `i * (n - 1)` to the
finite-chain-ring exponent.
-/

public section

open Finset

namespace TauCeti.FiniteChainRing

/-- The exponent indicator: `1` when `j / n < j ⌈/⌉ n ≤ i`, and `0` otherwise. -/
def epsilon (n i j : ℕ) : ℕ :=
  if j / n < j ⌈/⌉ n ∧ j ⌈/⌉ n ≤ i then 1 else 0

/-- Evaluates the exponent indicator in terms of floor and ceiling division.
Deliberately not `@[simp]`: unfolding `epsilon` would preempt the bounded simp equations. -/
theorem epsilon_apply (n i j : ℕ) :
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

end TauCeti.FiniteChainRing
