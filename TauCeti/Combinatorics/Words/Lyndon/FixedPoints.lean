/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Data.Fin.Tuple.Standardize
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Combinatorics.Words.Lyndon.GesselReutenauer
import TauCeti.Combinatorics.Words.Lyndon.Multiplicity
import TauCeti.GroupTheory.Perm.Partition

/-!
# Fixed points of standardizations

Over a finite linearly ordered alphabet `α` with `q` letters, `Tuple.sum_card_fixed_standardize`
counts the fixed points of the standardizations of all words of length `n`:
`∑ i, #{j | standardize i j = j} = q + q ^ 2 + ⋯ + q ^ n`.

The Gessel–Reutenauer bijection `TauCeti.exists_equiv_lyndonMultiset` matches the cycle lengths
of `Tuple.standardize i` with the lengths of the Lyndon words of a multiset of total length `n`,
so the fixed points of `Tuple.standardize i` correspond to the one-letter Lyndon words `[a]` of
that multiset. The multiplicity of `[a]` is the number of `m` with `1 ≤ m ≤ n` for which the
multiset contains `m` copies of `[a]`, and the multisets containing `m` copies of `[a]` are
counted by `TauCeti.LyndonMultiset.card_replicate_letterFactor_le_eq_pow`: there are
`q ^ (n - m)` of them. Summing over the `q` letters and over `m` gives the formula, which holds
for every alphabet size `q`, prime power or not.

Divided by `qⁿ`, this is the expected number `1 + 1/q + ⋯ + 1/q^(n-1)` of fixed points of a
`q`-shuffle of `n` cards.

## References

* J. Fulman, *The combinatorics of biased riffle shuffles*, arXiv:math/9712240v1, §3, Corollary 2
  and Remark 1.
* P. Diaconis, M. McGrath and J. Pitman, *Riffle shuffles, cycles, and descents*, Combinatorica
  15 (1995), 11–29.
-/

public section

open Finset TauCeti TauCeti.LyndonMultiset

namespace Tuple

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The multiplicity of the one-letter factor `[a]` in a Lyndon multiset of total length `n` is
the number of `m < n` for which the multiset contains `m + 1` copies of `[a]`. -/
private theorem count_letterFactor_eq_card_filter (s : LyndonMultiset α n) (a : α) :
    s.val.count (letterFactor a) =
      #{m ∈ range n | Multiset.replicate (m + 1) (letterFactor a) ≤ s.val} := by
  simp_rw [← Multiset.le_count_iff_replicate_le]
  have h := count_letterFactor_le s a
  rw [show {m ∈ range n | m + 1 ≤ s.val.count (letterFactor a)} =
      range (s.val.count (letterFactor a)) by ext m; simp; omega, card_range]

variable (α) in
/-- Over a finite alphabet with `q` letters, the standardizations of the `qⁿ` words of length
`n` have `q + q ^ 2 + ⋯ + q ^ n` fixed points in total. -/
theorem sum_card_fixed_standardize [Fintype α] (n : ℕ) :
    ∑ i : Fin n → α, #{j | standardize i j = j} = ∑ j ∈ range n, Fintype.card α ^ (j + 1) := by
  obtain ⟨e, he⟩ := exists_equiv_lyndonMultiset α n
  calc ∑ i : Fin n → α, #{j | standardize i j = j}
      -- Fixed points of `standardize i` are the one-letter factors of `e i`.
      = ∑ a : α, ∑ m ∈ range n,
          #{i | Multiset.replicate (m + 1) (letterFactor a) ≤ (e i).val} := by
        simp_rw [← Equiv.Perm.count_one_fullCycleType_eq_card_filter, Equiv.Perm.fullCycleType_def,
          ← (he _).1, count_one_map_fst_eq_sum_count_letterFactor,
          count_letterFactor_eq_card_filter, card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun a _ ↦ sum_comm
    _ = ∑ _a : α, ∑ m ∈ range n, Fintype.card α ^ (n - (m + 1)) := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun m hm ↦ ?_
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← card_replicate_letterFactor_le_eq_pow a (mem_range.mp hm)]
        exact Nat.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)
    _ = ∑ j ∈ range n, Fintype.card α ^ (j + 1) := by
        rw [sum_const, card_univ, smul_eq_mul, mul_sum, ← sum_range_reflect]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [← pow_succ']
        have := mem_range.mp hj
        congr 1
        omega

end Tuple
