/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
-- Proof-only: Gauss's summation formula, sums over antidiagonals and counting with `sum_boole`.
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pairs and triples of natural numbers with bounded or prescribed sum

The pairs `(i, j)` of natural numbers with `i + j < m` are the union of the antidiagonals
`i + j = s` for `s < m`, and there are `m (m + 1) / 2` of them. The antidiagonal `i + j = n` has
`⌊(n + 1) / 2⌋` pairs with `i < j`. The pairs with sum `k` in a rectangle `[0, r) × [0, c)` are
counted too: for `k < c` there are `min (k + 1) r` of them. Similarly, there are
`binom(N - 1, 2)` ordered triples of positive integers with sum `N`.

## Main results

* `Finset.Nat.card_filter_fst_lt_snd_antidiagonal`: there are `⌊(n + 1) / 2⌋` pairs `(i, j)` with
  `i < j` and `i + j = n`.
* `Finset.Nat.two_mul_card_biUnion_range_antidiagonal`: the union of the antidiagonals
  `i + j = s` for `s < m` has `m (m + 1) / 2` elements.
* `Finset.Nat.card_filter_Icc_triple`: there are `binom(N - 1, 2)` ordered triples of positive
  integers with sum `N`.
* `Finset.Nat.card_filter_range_product_add_eq`: there are `min (k + 1) r - (k + 1 - c)` pairs
  `(i, j)` with `i < r`, `j < c` and `i + j = k`.
* `Finset.Nat.div_eq_zero_of_mem_antidiagonal`: both coordinates of any pair in `antidiagonal n`
  vanish upon Euclidean division by `d > n`.

## References

* `Finset.Nat.card_filter_range_product_add_eq` extends `card_filter_add_eq`, the case `k < c`, in
  `EnumerativeCombinatorics/PlanePartition/GeneratingFunction.lean`, and
  `Finset.Nat.card_filter_fst_lt_snd_antidiagonal` is a step inside the proof of
  `prod_inv_one_sub_eq_prod_upperCellsSumLt` in
  `EnumerativeCombinatorics/PlanePartition/Symmetric.lean`, both of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`).
-/

public section

namespace Finset.Nat

/-- **There are `m (m + 1) / 2` pairs of natural numbers with sum less than `m`**: the union of
the antidiagonals `i + j = s` for `s < m` has `m (m + 1) / 2` elements. -/
theorem two_mul_card_biUnion_range_antidiagonal (m : ℕ) :
    2 * ((range m).biUnion antidiagonal).card = m * (m + 1) := by
  rw [card_biUnion fun a _ b _ hab ↦ disjoint_left.mpr fun p ha hb ↦
    hab ((mem_antidiagonal.mp ha).symm.trans (mem_antidiagonal.mp hb))]
  simp_rw [card_antidiagonal]
  have h := sum_range_id_mul_two (m + 1)
  rw [sum_range_succ'] at h
  simpa [mul_comm] using h

/-- **The number of pairs with a given sum in a rectangle**: there are
`min (k + 1) r - (k + 1 - c)` pairs `(i, j)` with `i < r`, `j < c` and `i + j = k`, with truncated
subtraction. For `k < c` this is `min (k + 1) r`. -/
theorem card_filter_range_product_add_eq (r c k : ℕ) :
    #{p ∈ range r ×ˢ range c | p.1 + p.2 = k} = min (k + 1) r - (k + 1 - c) := by
  have h : {p ∈ range r ×ˢ range c | p.1 + p.2 = k} =
      (Ico (k + 1 - c) (min (k + 1) r)).image fun i ↦ (i, k - i) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_range, mem_image, mem_Ico, Prod.mk.injEq]
    exact ⟨fun _ ↦ ⟨i, by omega, rfl, by omega⟩, by rintro ⟨_, _, rfl, rfl⟩; omega⟩
  rw [h, card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h, Nat.card_Ico]

/-- There are `binom(N - 1, 2)` ordered triples of positive integers with sum `N`. -/
theorem card_filter_Icc_triple (N : ℕ) :
    #{x ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N | x.1 + x.2.1 + x.2.2 = N} = (N - 1).choose 2 := by
  have hc (a b : ℕ) : #{c ∈ Icc 1 N | a + b + c = N} = if a + b < N then 1 else 0 := by
    split_ifs with h
    · rw [Finset.card_eq_one]
      refine ⟨N - (a + b), ?_⟩
      ext c
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp only [Finset.mem_Icc]
      omega
  have hb (a : ℕ) : #{b ∈ Icc 1 N | a + b < N} = N - 1 - a := by
    have : ({b ∈ Icc 1 N | a + b < N} : Finset ℕ) = Ico 1 (N - a) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [this, Nat.card_Ico]
    omega
  rw [Finset.card_filter, Finset.sum_product]
  simp_rw [Finset.sum_product, ← Finset.card_filter, hc, Finset.sum_boole, Nat.cast_id, hb]
  -- Reflecting `a ↦ N - 1 - a` turns the sum into `∑_{1 ≤ j < N} (j - 1) = binom(N - 1, 2)`.
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
  rcases N with _ | N
  · simp
  calc _ = ∑ j ∈ range (N + 1), (j - 1) :=
        Finset.sum_congr (by simp) fun j hj ↦ by rw [Finset.mem_range] at hj; omega
    _ = (N + 1 - 1).choose 2 := by
        rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.choose_two_right,
          ← Finset.sum_range_id]
        simp

/-- Both coordinates of a pair in `antidiagonal n` vanish upon division by any `d > n`. -/
theorem div_eq_zero_of_mem_antidiagonal {d n : ℕ} {ij : ℕ × ℕ}
    (hn : n < d) (hij : ij ∈ antidiagonal n) :
    ij.1 / d = 0 ∧ ij.2 / d = 0 :=
  ⟨Nat.div_eq_of_lt ((HasAntidiagonal.antidiagonal.fst_le hij).trans_lt hn),
   Nat.div_eq_of_lt ((HasAntidiagonal.antidiagonal.snd_le hij).trans_lt hn)⟩

/-- **There are `⌊(n + 1) / 2⌋` pairs `(i, j)` of natural numbers with `i < j` and
`i + j = n`.** -/
@[simp]
theorem card_filter_fst_lt_snd_antidiagonal (n : ℕ) :
    #{p ∈ antidiagonal n | p.1 < p.2} = (n + 1) / 2 := by
  rw [card_filter, sum_antidiagonal_eq_sum_range_succ (fun i j ↦ if i < j then 1 else 0),
    ← card_filter, ← card_range ((n + 1) / 2)]
  congr 1
  grind

end Finset.Nat
