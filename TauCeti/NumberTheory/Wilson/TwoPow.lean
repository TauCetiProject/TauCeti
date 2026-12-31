/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Products of consecutive odd integers modulo a power of two

Gauss's generalization of Wilson's theorem says that the product of the units of `ℤ / N` is `-1`
when `N` is `4`, an odd prime power or twice one, and `1` otherwise. For `N = 2 ^ (s + 1)` the
units are the odd residues, and their product is `-1` exactly when `s = 1`; for `s = 0` both signs
agree modulo `2`. Any `2 ^ s` consecutive odd integers represent every odd residue modulo
`2 ^ (s + 1)` once, so their product has the same residue. This file proves the resulting
congruence for `m 2 ^ s` consecutive odd integers:

  `∏_{k < m 2^s} (2 (n + k) + 1) ≡ ε_s ^ m (mod 2 ^ (s + 1))`, with `ε_1 = -1` and `ε_s = 1`
  otherwise.

At `s = 1` this is the elementary fact that `(2n + 1)(2n + 3) ≡ -1 (mod 4)`. These congruences
govern ratios of factorials `2`-adically: the odd parts of `(2n)!` and of `n!` differ by the
product `(2n - 1)‼` of the first `n` odd numbers, and shifting `n` by `m 2 ^ s` multiplies it by a
product of the shape above.

## Main statements

* `Int.prod_range_two_mul_add_one_modEq`: the product of `m 2 ^ s` consecutive odd integers is
  `ε_s ^ m` modulo `2 ^ (s + 1)`.

## Implementation notes

The product `f(n)` of the `2 ^ s` odd integers starting at `2n + 1` satisfies
`f(n + 1) (2n + 1) = f(n) (2n + 1 + 2 ^ (s + 1))`, so it does not depend on `n` modulo
`2 ^ (s + 1)`. Starting the window at `1 - 2 ^ (s + 1)` makes it symmetric under `x ↦ -x`, which
gives `f_{s+1}(0) ≡ (-1) ^ (2 ^ s) f_s(0) ^ 2` modulo `2 ^ (s + 2)`, and the square of a number
congruent to `±1` modulo `2 ^ (s + 1)` is `1` modulo `2 ^ (s + 2)`.

## References

* C. F. Gauss, *Disquisitiones Arithmeticae*, art. 78.
-/

public section

open Finset

namespace Int

/-- Moving a window of `2 ^ s` consecutive odd integers up by `2` does not change its product
modulo `2 ^ (s + 1)`. -/
private lemma prod_range_add_one_modEq (s : ℕ) (n : ℤ) :
    ∏ k ∈ range (2 ^ s), (2 * (n + 1 + k) + 1) ≡ ∏ k ∈ range (2 ^ s), (2 * (n + k) + 1)
      [ZMOD 2 ^ (s + 1)] := by
  have key : (∏ k ∈ range (2 ^ s), (2 * (n + 1 + k) + 1)) * (2 * n + 1) =
      (∏ k ∈ range (2 ^ s), (2 * (n + k) + 1)) * (2 * n + 1 + 2 ^ (s + 1)) := by
    have h₁ := prod_range_succ' (fun k : ℕ ↦ 2 * (n + k) + 1) (2 ^ s)
    rw [prod_range_succ] at h₁
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
      add_zero] at h₁
    rw [pow_succ]
    convert h₁.symm using 2
    · exact prod_congr rfl fun k _ ↦ by ring
    · ring
  have hcop : IsCoprime ((2 : ℤ) ^ (s + 1)) (2 * n + 1) :=
    IsCoprime.pow_left ⟨-n, 1, by ring⟩
  refine (Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_right ?_))
  exact ⟨-(∏ k ∈ range (2 ^ s), (2 * (n + k) + 1)), by linear_combination (-1 : ℤ) * key⟩

/-- The product of `2 ^ s` consecutive odd integers does not depend, modulo `2 ^ (s + 1)`, on
where the window starts. -/
private lemma prod_range_modEq_prod_range (s : ℕ) (n : ℤ) :
    ∏ k ∈ range (2 ^ s), (2 * (n + k) + 1) ≡ ∏ k ∈ range (2 ^ s), (2 * (k : ℤ) + 1)
      [ZMOD 2 ^ (s + 1)] := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => exact (prod_range_add_one_modEq s i).trans ih
  | pred i ih =>
    have h := prod_range_add_one_modEq s (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

/-- The product of the first `2 ^ s` odd numbers is `-1` modulo `4` for `s = 1` and `1` modulo
`2 ^ (s + 1)` otherwise. -/
private lemma prod_range_two_mul_add_one_modEq_one (s : ℕ) :
    ∏ k ∈ range (2 ^ s), (2 * (k : ℤ) + 1) ≡ if s = 1 then -1 else 1 [ZMOD 2 ^ (s + 1)] := by
  induction s with
  | zero => simp
  | succ s ih =>
    -- The window starting at `1 - 2 ^ (s + 1)` is symmetric under `x ↦ -x`.
    have hsym : ∏ k ∈ range (2 ^ (s + 1)), (2 * (-(2 : ℤ) ^ s + k) + 1) =
        (-1) ^ 2 ^ s * (∏ k ∈ range (2 ^ s), (2 * (k : ℤ) + 1)) ^ 2 := by
      have hneg : ∏ k ∈ range (2 ^ s), (2 * (-(2 : ℤ) ^ s + k) + 1) =
          ∏ k ∈ range (2 ^ s), -(2 * (k : ℤ) + 1) := by
        rw [← prod_range_reflect]
        refine prod_congr rfl fun k hk ↦ ?_
        rw [Nat.cast_sub (by have := mem_range.mp hk; omega), Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        ring
      rw [pow_succ, mul_two, prod_range_add, hneg, prod_neg, card_range, sq, mul_assoc]
      congr 2
      exact prod_congr rfl fun k _ ↦ by push_cast; ring
    have h := prod_range_modEq_prod_range (s + 1) (-(2 : ℤ) ^ s)
    rw [hsym] at h
    refine h.symm.trans ?_
    -- A square of a number congruent to `±1` modulo `2 ^ (s + 1)` is `1` modulo `2 ^ (s + 2)`.
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ih.symm
    have hε : (if s = 1 then (-1 : ℤ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
    have hsq : (∏ k ∈ range (2 ^ s), (2 * (k : ℤ) + 1)) ^ 2 ≡ 1 [ZMOD 2 ^ (s + 1 + 1)] := by
      refine Int.modEq_iff_dvd.mpr ⟨-((if s = 1 then -1 else 1) * t + 2 ^ s * t ^ 2), ?_⟩
      have hP : ∏ k ∈ range (2 ^ s), (2 * (k : ℤ) + 1) =
          (if s = 1 then -1 else 1) + 2 ^ (s + 1) * t := by linear_combination ht
      rw [hP]
      linear_combination (-1 : ℤ) * hε
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have hev : Even (2 ^ s) := (Nat.even_pow.mpr ⟨even_two, hs.ne'⟩)
      rw [hev.neg_one_pow, one_mul]
      split_ifs with h
      · omega
      · exact hsq

/-- **Products of consecutive odd integers modulo a power of two.** The product of the
`m 2 ^ s` consecutive odd integers starting at `2n + 1` is congruent to `(-1) ^ m` modulo `4`
when `s = 1`, and to `1` modulo `2 ^ (s + 1)` otherwise. This is Gauss's generalization of
Wilson's theorem for the modulus `2 ^ (s + 1)`, whose units are the odd residues. -/
theorem prod_range_two_mul_add_one_modEq (n : ℤ) (m s : ℕ) :
    ∏ k ∈ range (m * 2 ^ s), (2 * (n + k) + 1) ≡ (if s = 1 then -1 else 1) ^ m
      [ZMOD 2 ^ (s + 1)] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_one_mul, prod_range_add, pow_succ (if s = 1 then (-1 : ℤ) else 1) m]
    refine ih.mul ?_
    have h := (prod_range_modEq_prod_range s (n + (m * 2 ^ s : ℕ))).trans
      (prod_range_two_mul_add_one_modEq_one s)
    convert h using 3 with k
    push_cast
    ring

end Int
