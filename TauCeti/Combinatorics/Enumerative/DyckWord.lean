/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Basic lemmas for Dyck steps and Dyck words, and the reversal of a Dyck word

The numbers of up and down steps of a list of Dyck steps add up to its length
(`List.count_U_add_count_D`). The steps of `p + q` and of `p.nest` are `p ++ q` and `U p D`
(`DyckWord.toList_add`, `DyckWord.toList_nest`). A Dyck word of semilength `0` is empty
(`DyckWord.semilength_eq_zero_iff`, `DyckWord.sum_semilength_zero`), and a sum over the Dyck words
of semilength `n + 1` splits by the first-return decomposition `U p D q` into a sum over pairs of
Dyck words of semilengths adding up to `n` (`DyckWord.sum_semilength_succ`). The walks with the
steps of the Dyck words, `1` for `U` and `-1` for `D`, are the nonnegative walks with steps `1` and
`-1` that start and end at `0` (`DyckWord.exists_count_sub_count_eq_iff`).

Reading a Dyck path from right to left, which exchanges the up and the down steps, gives another
Dyck path of the same semilength, `DyckWord.reverse`.
-/

public section

namespace List

/-- The numbers of `U` and `D` steps in a list sum to its length. -/
theorem count_U_add_count_D (l : List DyckStep) :
    l.count DyckStep.U + l.count DyckStep.D = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp <;> omega

/-- Exchanging the steps `U` and `D` turns the `D` steps into the `U` steps. -/
@[simp]
theorem count_U_map_swap (l : List DyckStep) :
    (l.map (Equiv.swap DyckStep.U DyckStep.D)).count DyckStep.U = l.count DyckStep.D := by
  simpa using l.count_map_of_injective _ (Equiv.swap DyckStep.U DyckStep.D).injective .D

/-- Exchanging the steps `U` and `D` turns the `U` steps into the `D` steps. -/
@[simp]
theorem count_D_map_swap (l : List DyckStep) :
    (l.map (Equiv.swap DyckStep.U DyckStep.D)).count DyckStep.D = l.count DyckStep.U := by
  simpa using l.count_map_of_injective _ (Equiv.swap DyckStep.U DyckStep.D).injective .U

/-- If a list of steps is reversed and `U` and `D` are exchanged, the steps `U` among the first `k`
steps of the result are the steps `D` among the last `k` steps of the list. -/
theorem count_U_take_reverse_map_swap (l : List DyckStep) (k : ℕ) :
    ((l.map (Equiv.swap DyckStep.U DyckStep.D)).reverse.take k).count DyckStep.U =
      (l.drop (l.length - k)).count DyckStep.D := by
  rw [take_reverse, length_map, ← map_drop, count_reverse, count_U_map_swap]

/-- If a list of steps is reversed and `U` and `D` are exchanged, the steps `D` among the first `k`
steps of the result are the steps `U` among the last `k` steps of the list. -/
theorem count_D_take_reverse_map_swap (l : List DyckStep) (k : ℕ) :
    ((l.map (Equiv.swap DyckStep.U DyckStep.D)).reverse.take k).count DyckStep.D =
      (l.drop (l.length - k)).count DyckStep.U := by
  rw [take_reverse, length_map, ← map_drop, count_reverse, count_D_map_swap]

end List

namespace DyckWord

/-- The steps of a concatenation of Dyck words are those of the first word followed by those of
the second. -/
@[simp]
theorem toList_add (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := (rfl)

/-- The steps of the nested Dyck word `p.nest` are an up step, the steps of `p`, and a down
step. -/
@[simp]
theorem toList_nest (p : DyckWord) :
    p.nest.toList = [DyckStep.U] ++ p.toList ++ [DyckStep.D] := (rfl)

/-- A Dyck word has semilength `0` exactly when it is empty. -/
@[simp]
theorem semilength_eq_zero_iff {p : DyckWord} : p.semilength = 0 ↔ p = 0 := by
  refine ⟨fun h => toList_eq_nil.mp (List.eq_nil_of_length_eq_zero ?_),
    fun h => h ▸ semilength_zero⟩
  rw [← two_mul_semilength_eq_length, h]

/-- The only Dyck word of semilength `0` is the empty word, so a sum over the Dyck words of
semilength `0` is the value at the empty word. -/
theorem sum_semilength_zero {M : Type*} [AddCommMonoid M] (g : DyckWord → M) :
    ∑ p : {p : DyckWord // p.semilength = 0}, g p.val = g 0 :=
  Finset.sum_eq_single (f := fun p : {p : DyckWord // p.semilength = 0} => g p.val) ⟨0, rfl⟩
    (fun p _ h => (h (Subtype.ext (semilength_eq_zero_iff.mp p.prop))).elim)
    fun h => (h (Finset.mem_univ _)).elim

/-- The **reversal** of a Dyck word: its steps in the reverse order, with `U` and `D` exchanged. The
path of `p.reverse` is the mirror image of the path of `p` in a vertical line. -/
def reverse (p : DyckWord) : DyckWord where
  toList := (p.toList.map (Equiv.swap DyckStep.U DyckStep.D)).reverse
  count_U_eq_count_D := by simp [p.count_U_eq_count_D]
  count_D_le_count_U i := by
    -- The first `i` steps of the reversal are the last `i` steps of `p`.
    have h := p.count_D_le_count_U (p.toList.length - i)
    have h' := p.count_U_eq_count_D
    rw [← List.take_append_drop (p.toList.length - i) p.toList, List.count_append,
      List.count_append] at h'
    rw [List.count_U_take_reverse_map_swap, List.count_D_take_reverse_map_swap]
    omega

/-- The steps of the reversal of a Dyck word. -/
@[simp]
theorem toList_reverse (p : DyckWord) :
    p.reverse.toList = (p.toList.map (Equiv.swap DyckStep.U DyckStep.D)).reverse := (rfl)

/-- Reversing a Dyck word twice gives the word back. -/
@[simp]
theorem reverse_reverse (p : DyckWord) : p.reverse.reverse = p := by
  ext1
  simp [Function.comp_def]

/-- Reversal is injective on Dyck words. -/
theorem reverse_injective : Function.Injective reverse :=
  Function.LeftInverse.injective reverse_reverse

/-- Two Dyck words are equal exactly when their reversals are. -/
@[simp]
theorem reverse_inj {p q : DyckWord} : p.reverse = q.reverse ↔ p = q :=
  reverse_injective.eq_iff

/-- Reversal preserves the semilength. -/
@[simp]
theorem semilength_reverse (p : DyckWord) : p.reverse.semilength = p.semilength := by
  simp [semilength_eq_count_D, p.count_U_eq_count_D]

/-- The reversal of the empty word is empty. -/
@[simp]
theorem reverse_zero : (0 : DyckWord).reverse = 0 := by
  rw [← semilength_eq_zero_iff, semilength_reverse, semilength_zero]

/-- Reversal exchanges the order of a concatenation. -/
@[simp]
theorem reverse_add (p q : DyckWord) : (p + q).reverse = q.reverse + p.reverse := by
  ext1
  simp

/-- The reversal of `U p D` is `U p.reverse D`. -/
@[simp]
theorem reverse_nest (p : DyckWord) : p.nest.reverse = p.reverse.nest := by
  ext1
  simp

open BinaryTree Finset in
/-- **First-return decomposition of Dyck words.** Every Dyck word of semilength `n + 1` is
`p.nest + q` for unique Dyck words `p` and `q` whose semilengths add up to `n`, so a sum over the
Dyck words of semilength `n + 1` is a double sum over such pairs. -/
theorem sum_semilength_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (g : DyckWord → M) :
    ∑ p : {p : DyckWord // p.semilength = n + 1}, g p.val =
      ∑ ij ∈ antidiagonal n, ∑ p : {p : DyckWord // p.semilength = ij.1},
        ∑ q : {q : DyckWord // q.semilength = ij.2}, g (p.val.nest + q.val) := by
  -- Transport sums over Dyck words of a given semilength to sums over binary trees.
  have h (m : ℕ) (f : DyckWord → M) : ∑ p : {p : DyckWord // p.semilength = m}, f p.val =
      ∑ b ∈ treesOfNumNodesEq m, f (ofTree b) := by
    rw [← sum_coe_sort (treesOfNumNodesEq m)]
    exact Fintype.sum_equiv (equivTreesOfNumNodesEq m) _ _ fun p => by
      rw [equivTreesOfNumNodesEq_apply_coe, ofTree_toTree]
  rw [h, treesOfNumNodesEq_succ, sum_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [sum_map, sum_product]
    -- `ofTree (l △ r)` unfolds to `(ofTree l).nest + ofTree r`.
    exact ((h ij.1 fun p => ∑ q : {q : DyckWord // q.semilength = ij.2}, g (p.nest + q.val)).trans
      (sum_congr rfl fun l _ => h ij.2 fun q => g ((ofTree l).nest + q))).symm
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, disjoint_left]
    aesop

/-- **The walks of Dyck words are the Dyck paths.** The heights `S 0, …, S (2 * n)` of a walk are
the numbers of steps `U` minus the numbers of steps `D` in the prefixes of a Dyck word of semilength
`n` exactly when the walk starts and ends at `0`, has steps `1` and `-1`, and stays nonnegative. -/
theorem exists_count_sub_count_eq_iff {n : ℕ} {S : ℕ → ℤ} :
    (∃ p : DyckWord, p.semilength = n ∧ ∀ k ≤ 2 * n,
        ((p.toList.take k).count DyckStep.U : ℤ) - (p.toList.take k).count DyckStep.D = S k) ↔
      S 0 = 0 ∧ (∀ k < 2 * n, |S (k + 1) - S k| = 1) ∧ (∀ k ≤ 2 * n, 0 ≤ S k) ∧
        S (2 * n) = 0 := by
  constructor
  · rintro ⟨p, rfl, hp⟩
    have hlen := p.two_mul_semilength_eq_length
    refine ⟨by simpa using (hp 0 (Nat.zero_le _)).symm, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · have hkl : k < p.toList.length := by omega
      rw [← hp k hk.le, ← hp (k + 1) hk, List.take_succ_eq_append_getElem hkl]
      cases p.toList[k] <;> simp
    · have := p.count_D_le_count_U k
      rw [← hp k hk]
      omega
    · rw [← hp _ le_rfl, hlen, List.take_length, p.count_U_eq_count_D, sub_self]
  · rintro ⟨h0, hstep, hnonneg, hend⟩
    set l : List DyckStep :=
      List.ofFn fun i : Fin (2 * n) ↦ if S (i + 1) - S i = 1 then DyckStep.U else DyckStep.D with hl
    have hlen : l.length = 2 * n := by simp [hl]
    have hcount (k : ℕ) (hk : k ≤ 2 * n) :
        ((l.take k).count DyckStep.U : ℤ) - (l.take k).count DyckStep.D = S k := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have hget : l[k]? = some (if S (k + 1) - S k = 1 then DyckStep.U else DyckStep.D) := by
          simp [hl, Nat.lt_of_succ_le hk]
        have ih := ih (Nat.le_of_succ_le hk)
        rw [List.take_add_one, hget]
        rcases eq_or_eq_neg_of_abs_eq (hstep k hk) with h | h <;> simp [h] <;> omega
    have hU : l.count DyckStep.U = l.count DyckStep.D := by
      have := hcount _ le_rfl
      rw [← hlen, List.take_length, hlen, hend] at this
      omega
    refine ⟨⟨l, hU, fun k ↦ ?_⟩, Nat.eq_of_mul_eq_mul_left two_pos
      (two_mul_semilength_eq_length.trans hlen), hcount⟩
    rcases le_total k (2 * n) with hk | hk
    · have := hcount k hk
      have := hnonneg k hk
      omega
    · rw [List.take_of_length_le (hlen.trans_le hk), hU]

end DyckWord
