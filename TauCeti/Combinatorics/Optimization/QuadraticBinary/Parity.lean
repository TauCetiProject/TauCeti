/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The parity of a configuration and descending walks on the cube

The parity of a configuration `x : ι → Bool` is the product `∏ i, spin x i` of its spins, the
top character of the Boolean cube. Flipping one bit changes its sign, so a function of the
configuration that does not change when some bit is flipped is orthogonal to the parity
(`TauCeti.sum_prod_spin_mul_eq_zero_of_bitFlip`). An Ising energy is a polynomial of degree at
most two in the spins, so on at least three variables it is orthogonal to the parity
(`TauCeti.sum_prod_spin_mul_ising_eq_zero`).

Along a walk `y 0, y 1, …` through the cube by single bit flips the parity alternates in sign.
If such a walk visited all `2 ^ n` configurations, `n` being the number of variables, the sum
of a function `E` against the parity would be, up to sign, the alternating sum of `E` along
the walk. When `E` strictly decreases along the walk, that alternating sum has an even number
of terms and is positive. Hence a function orthogonal to the parity cannot strictly decrease
along a walk of single bit flips through every configuration: such a walk `y 0, …, y m`
satisfies `m + 2 ≤ 2 ^ n` (`TauCeti.add_two_le_two_pow_card_of_bitFlip`). In particular a
walk of single bit flips that strictly lowers an Ising energy on at least three variables makes
at most `2 ^ n - 2` flips. This sharpens the bound `2 ^ n - 1`, which only uses that the
configurations of a strictly descending walk are distinct.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A function that does not change when bit `i` is flipped is orthogonal to the parity
`∏ j, spin x j`. -/
theorem sum_prod_spin_mul_eq_zero_of_bitFlip {g : (ι → Bool) → ℝ} (i : ι)
    (hg : ∀ x, g (bitFlip i x) = g x) : ∑ x, (∏ j, spin x j) * g x = 0 := by
  have h := Equiv.sum_comp (bitFlip i) fun x ↦ (∏ j, spin x j) * g x
  simp only [hg, prod_spin_bitFlip, mem_univ, ↓reduceIte, neg_mul, one_mul,
    sum_neg_distrib] at h
  linarith

/-- On at least three variables, every Ising energy is orthogonal to the parity
`∏ j, spin x j`: each of its terms omits some variable. -/
theorem sum_prod_spin_mul_ising_eq_zero (hι : 2 < Fintype.card ι) (J : Matrix ι ι ℝ)
    (h : ι → ℝ) : ∑ x, (∏ l, spin x l) * ising J h x = 0 := by
  have hfree (j k : ι) : ∃ i, j ≠ i ∧ k ≠ i := by
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := {j, k}) (t := univ)
      (card_le_two.trans_lt hι)
    simp only [mem_insert, mem_singleton, not_or] at hi
    exact ⟨i, Ne.symm hi.1, Ne.symm hi.2⟩
  have hpair (j k : ι) : ∑ x, (∏ l, spin x l) * (J j k * spin x j * spin x k) = 0 := by
    obtain ⟨i, hj, hk⟩ := hfree j k
    exact sum_prod_spin_mul_eq_zero_of_bitFlip i fun x ↦ by
      rw [spin_bitFlip_of_ne hj, spin_bitFlip_of_ne hk]
  have hone (j : ι) : ∑ x, (∏ l, spin x l) * (h j * spin x j) = 0 := by
    obtain ⟨i, hj, -⟩ := hfree j j
    exact sum_prod_spin_mul_eq_zero_of_bitFlip i fun x ↦ by rw [spin_bitFlip_of_ne hj]
  simp only [ising_def, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm, sum_eq_zero fun j _ ↦ by rw [sum_comm]; exact sum_eq_zero fun k _ ↦ hpair j k,
    zero_add, sum_comm]
  exact sum_eq_zero fun j _ ↦ hone j

/-- The alternating sum of an even number of terms is the sum of the differences of
consecutive pairs. -/
private theorem sum_range_two_mul_neg_one_pow_mul (a : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (2 * N), (-1) ^ k * a k = ∑ j ∈ range N, (a (2 * j) - a (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, pow_succ, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul, mul_neg, mul_one, neg_mul]
    ring

/-- Along a walk of single bit flips, the parity of `y k` is `(-1) ^ k` times that of `y 0`. -/
private theorem prod_spin_eq_neg_one_pow_mul {y : ℕ → ι → Bool} {m : ℕ}
    (hflip : ∀ k < m, ∃ i, y (k + 1) = bitFlip i (y k)) {k : ℕ} (hk : k ≤ m) :
    ∏ j, spin (y k) j = (-1) ^ k * ∏ j, spin (y 0) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i, hi⟩ := hflip k hk
    rw [hi, prod_spin_bitFlip, ih (Nat.le_of_succ_le hk), pow_succ]
    simp

/-- Let `E` be a function of the configurations of a nonempty finite set of variables that is
orthogonal to the parity `∏ j, spin x j`. A walk `y 0, …, y m` through the configurations by
single bit flips, along which `E` strictly decreases, does not visit every configuration:
`m + 2 ≤ 2 ^ card ι`. -/
theorem add_two_le_two_pow_card_of_bitFlip [Nonempty ι] {E : (ι → Bool) → ℝ}
    (hE : ∑ x, (∏ j, spin x j) * E x = 0) {y : ℕ → ι → Bool} {m : ℕ}
    (hflip : ∀ k < m, ∃ i, y (k + 1) = bitFlip i (y k))
    (hlt : ∀ k < m, E (y (k + 1)) < E (y k)) : m + 2 ≤ 2 ^ Fintype.card ι := by
  by_contra! hm
  have hanti : StrictAntiOn (E ∘ y) (Set.Iic m) := strictAntiOn_Iic_of_succ_lt hlt
  have hinj : Set.InjOn y (range (m + 1)) := by
    intro k hk l hl hkl
    simp only [coe_range, Set.mem_Iio] at hk hl
    exact hanti.injOn (Nat.le_of_lt_succ hk) (Nat.le_of_lt_succ hl) (congrArg E hkl)
  have hcard : #((range (m + 1)).image y) = m + 1 := by
    rw [card_image_of_injOn hinj, card_range]
  have huniv : (range (m + 1)).image y = univ := by
    have hle := card_le_univ ((range (m + 1)).image y)
    rw [hcard, Fintype.card_fun, Fintype.card_bool] at hle
    refine eq_univ_of_card _ ?_
    rw [hcard, Fintype.card_fun, Fintype.card_bool]
    omega
  have hsize : m + 1 = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← hcard, huniv, card_univ, Fintype.card_fun, Fintype.card_bool, ← pow_succ',
      Nat.sub_add_cancel Fintype.card_pos]
  -- Summing over the walk instead of over all configurations factors out the parity of `y 0`.
  rw [← huniv, sum_image hinj, hsize] at hE
  rw [sum_congr rfl fun k hk ↦ by
    rw [prod_spin_eq_neg_one_pow_mul hflip (by have := mem_range.mp hk; omega),
      mul_comm _ (∏ j, spin (y 0) j), mul_assoc],
    ← mul_sum, sum_range_two_mul_neg_one_pow_mul (fun k ↦ E (y k))] at hE
  have hpos : 0 < ∑ j ∈ range (2 ^ (Fintype.card ι - 1)), (E (y (2 * j)) - E (y (2 * j + 1))) :=
    sum_pos (fun j hj ↦ sub_pos.mpr (hlt _ (by have := mem_range.mp hj; omega)))
      (nonempty_range_iff.mpr (pow_ne_zero _ two_ne_zero))
  have hpar : ∏ j, spin (y 0) j ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ by rw [spin_def]; split <;> norm_num
  exact (mul_ne_zero hpar hpos.ne') hE

end TauCeti
