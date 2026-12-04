/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Index arithmetic for finite-chain-ring exponents

The indicator `epsilon` records a strict gap between floor and ceiling division.
On the exponent range it counts nonmultiples, using `Nat.Ioc_filter_dvd_card_eq_div`
to count the complementary multiples.
-/

public section

open Finset

namespace TauCeti.FiniteChainRing

/-- The exponent indicator: `1` when `j / n < j ⌈/⌉ n ≤ i`, and `0` otherwise
(Antieau–Krause–Nikolaus, arXiv:2405.04329v1). -/
def epsilon (n i j : ℕ) : ℕ :=
  if j / n < j ⌈/⌉ n ∧ j ⌈/⌉ n ≤ i then 1 else 0

/-- Compute `epsilon n i j` by testing the floor and ceiling quotients of `j` by `n`. -/
@[simp] theorem epsilon_apply (n i j : ℕ) :
    epsilon n i j = if j / n < j ⌈/⌉ n ∧ j ⌈/⌉ n ≤ i then 1 else 0 := by
  rfl

/-- For positive `n`, the floor quotient is below the ceiling quotient exactly
when `n` does not divide `j`. -/
theorem div_lt_ceilDiv_iff_not_dvd {n j : ℕ} (hn : 0 < n) :
    j / n < j ⌈/⌉ n ↔ ¬n ∣ j := by
  rw [← not_le, ceilDiv_le_iff_le_mul hn, Nat.mul_comm n, Nat.dvd_iff_le_div_mul]

/-- For positive `n`, the predecessor of a positive multiple of `n` has quotient one less. -/
theorem pred_mul_div {n i : ℕ} (hn : 0 < n) :
    (i * n - 1) / n = i - 1 := by
  by_cases hi : i = 0
  · simp [hi]
  have hi' : 0 < i := Nat.pos_of_ne_zero hi
  have hs : i * n - 1 + 1 = i * n := Nat.sub_add_cancel (Nat.mul_pos hi' hn)
  have hdvd : n ∣ i * n - 1 + 1 := hs ▸ dvd_mul_left n i
  have hsucc := Nat.succ_div_of_dvd hdvd
  rw [hs, Nat.mul_div_cancel i hn] at hsucc
  omega

/-- Up to `i * n`, the exponent indicator is `0` on multiples of `n` and `1` elsewhere. -/
theorem epsilon_eq_ite_of_le_mul {n i j : ℕ} (hj : j ≤ i * n) :
    epsilon n i j = if n ∣ j then 0 else 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hj₀ : j = 0 := by simpa only [Nat.mul_zero, Nat.le_zero] using hj
    simp [hj₀]
  have hceil : j ⌈/⌉ n ≤ i :=
    (ceilDiv_le_iff_le_mul hn).2 (by simpa only [Nat.mul_comm n i] using hj)
  have hgap := div_lt_ceilDiv_iff_not_dvd (n := n) (j := j) hn
  simp only [epsilon_apply, hceil, and_true, hgap, ite_not]

/-- The sum of the exponent indicator over `1 ≤ j ≤ i * n - 1` is `i * (n - 1)`. -/
theorem sum_epsilon_eq_mul_pred (n i : ℕ) :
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
  have hquot : (i * n - 1) / n = i - 1 := pred_mul_div hn
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Ioc 0 (i * n - 1)) (fun j ↦ n ∣ j)
  simp only [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc, Nat.sub_zero, hquot] at hcard
  rw [hsum, Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

end TauCeti.FiniteChainRing
