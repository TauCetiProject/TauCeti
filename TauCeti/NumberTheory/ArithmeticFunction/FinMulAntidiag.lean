/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# Dirichlet powers of `ζ` count ordered factorizations

The value at `n` of the `k`-th Dirichlet power `ζ ^ k` of the arithmetic function `ζ` is the number
of ordered factorizations of `n` into `k` factors. Summing over `n ≤ N` counts the `k`-tuples of
positive integers with product at most `N`.

## Main results

* `ArithmeticFunction.card_finMulAntidiag`: the number of ordered factorizations is `(ζ ^ k) n`.
* `ArithmeticFunction.card_piFinset_Icc_filter_prod_le`: the number of `k`-tuples of positive
  integers with product at most `N` is `∑_{0 < n ≤ N} (ζ ^ k) n`.
-/

public section

open Finset
open scoped ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The number of ordered factorizations of `n` into `k` factors is `(ζ ^ k) n`. -/
theorem card_finMulAntidiag (k n : ℕ) : #(Nat.finMulAntidiag k n) = (ζ ^ k) n := by
  induction k generalizing n with
  | zero =>
    rcases eq_or_ne n 1 with rfl | hn
    · simp [Nat.finMulAntidiag_one]
    · simp [Nat.finMulAntidiag_zero_left hn, one_apply_ne hn]
  | succ k ih =>
    -- Split off the first factor `a 0`.
    rw [pow_succ', ArithmeticFunction.mul_apply,
      card_eq_sum_card_fiberwise (t := n.divisorsAntidiagonal)
        (f := fun a ↦ (a 0, ∏ i : Fin k, a i.succ)) fun a ha ↦ by
        simpa [Fin.prod_univ_succ] using ha]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpn, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have h1 : p.1 ≠ 0 := left_ne_zero_of_mul (hpn ▸ hn)
    have h2 : p.2 ≠ 0 := right_ne_zero_of_mul (hpn ▸ hn)
    rw [zeta_apply_ne h1, one_mul, ← ih]
    refine card_nbij' Fin.tail (fun b ↦ Fin.cons p.1 b) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
      (fun a ha ↦ ?_) fun b _ ↦ Fin.tail_cons (α := fun _ ↦ ℕ) p.1 b
    · have ha2 := (mem_filter.mp ha).2
      exact Nat.mem_finMulAntidiag.mpr ⟨congrArg Prod.snd ha2, h2⟩
    · have hb1 := (Nat.mem_finMulAntidiag.mp hb).1
      refine mem_filter.mpr ⟨Nat.mem_finMulAntidiag.mpr ⟨?_, hn⟩, ?_⟩
      · simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hb1] using hpn
      · simp only [Fin.cons_zero, Fin.cons_succ, hb1]
    · rw [← congrArg Prod.fst (mem_filter.mp ha).2]
      exact Fin.cons_self_tail a

/-- The number of `k`-tuples of positive integers with product at most `N` is the sum of
`(ζ ^ k) n` over `0 < n ≤ N`. -/
theorem card_piFinset_Icc_filter_prod_le (k N : ℕ) :
    #{a ∈ Fintype.piFinset fun _ : Fin k ↦ Icc 1 N | ∏ i, a i ≤ N} =
      ∑ n ∈ Ioc 0 N, (ζ ^ k) n := by
  rw [card_eq_sum_card_fiberwise (t := Ioc 0 N) (f := fun a ↦ ∏ i, a i) fun a ha ↦ by
    simp only [coe_filter, Fintype.mem_piFinset, mem_Icc, Set.mem_ofPred_eq] at ha
    exact mem_coe.mpr (mem_Ioc.mpr ⟨prod_pos fun i _ ↦ (ha.1 i).1, ha.2⟩)]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
  rw [← card_finMulAntidiag]
  congr 1
  ext a
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, Nat.mem_finMulAntidiag]
  refine ⟨fun h ↦ ⟨h.2, hn0.ne'⟩, fun h ↦ ⟨⟨fun i ↦ ?_, h.1.trans_le hnN⟩, h.1⟩⟩
  have hi : a i ∣ n := h.1 ▸ dvd_prod_of_mem a (mem_univ i)
  exact ⟨Nat.pos_of_dvd_of_pos hi hn0, (Nat.le_of_dvd hn0 hi).trans hnN⟩

end ArithmeticFunction
