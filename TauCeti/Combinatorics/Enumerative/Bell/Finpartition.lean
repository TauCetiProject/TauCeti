/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Order.Partition.Finpartition

/-!
# Partitions with prescribed block sizes

Mathlib's `Multiset.bell m` is defined by a closed formula, equal to
`m.sum ! / (∏ i ∈ m, i ! * ∏ j, (m.count j)!)` (`Multiset.bell_eq`), and is described as the
number of partitions of a set of `m.sum` elements whose blocks have the sizes listed in `m`.
This file proves that description: a finite set `s` has exactly `Multiset.bell m` finite
partitions whose multiset of block sizes is `m`, provided the entries of `m` are positive and sum
to `#s` (`Finpartition.card_filter_map_card_parts_eq_bell`). The entries must be positive, since
no partition has an empty block while `Multiset.bell {0} = 1`.

This is the orbit count behind block-size statistics of random partitions: a law on the
partitions of `s` that is invariant under relabelling gives the same mass to each of the
`Multiset.bell m` partitions with block sizes `m`.

The proof counts in two ways the pairs of a partition with block sizes `a ::ₘ m` and one of its
blocks of size `a`. Removing the block gives a partition of the rest of `s` with block sizes `m`,
and conversely any `a`-element subset of `s` can be added to such a partition as a new block.
Hence `#{P} * count a (a ::ₘ m) = (#s choose a) * #{Q}`, which is the recursion of
`Multiset.bell` (`Multiset.bell_cons_mul_count`).

## Main statements

* `Multiset.bell_cons_mul_count`: `(a ::ₘ m).bell * count a (a ::ₘ m) = (m.sum + a choose a) *
  m.bell` for `a ≠ 0`.
* `Multiset.bell_pos`: `Multiset.bell m` is positive.
* `Finpartition.card_filter_map_card_parts_eq_bell`: a finite set `s` has `Multiset.bell m`
  partitions with block sizes `m`, if `0 ∉ m` and `m.sum = #s`.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, §3.3, Theorem A, p. 134: the coefficients
  of the partial Bell polynomials, which count the partitions of a set by their block sizes.
-/

public section

open Finset Nat

namespace Multiset

/-- The multiset Bell numbers are positive. -/
theorem bell_pos (m : Multiset ℕ) : 0 < m.bell := by
  have h := bell_mul_eq m
  have : m.sum ! ≠ 0 := factorial_ne_zero _
  rw [← h] at this
  exact Nat.pos_of_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul this))

/-- The recursion of the multiset Bell numbers obtained by removing one block of size `a`:
`(a ::ₘ m).bell * count a (a ::ₘ m) = (m.sum + a choose a) * m.bell`.

Mathlib proves this as a private lemma of `Mathlib.Combinatorics.Enumerative.Bell` (by the
authors of that file, Antoine Chambert-Loir, María-Inés de Frutos-Fernández, Yu Shao, Beibei
Xiong, Weijie Jiang and Yi Yuan), which cannot be used outside it. The statement and proof are
copied from there unchanged. -/
theorem bell_cons_mul_count (m : Multiset ℕ) {a : ℕ} (ha : a ≠ 0) :
    (a ::ₘ m).bell * (a ::ₘ m).count a = (m.sum + a).choose a * m.bell := by
  let rest := ∏ j ∈ (m.toFinset.erase 0).erase a, (m.count j)!
  have hrest : rest = ∏ j ∈ ((a ::ₘ m).toFinset.erase 0).erase a, ((a ::ₘ m).count j)! := by
    unfold rest
    congr! 1 with j hj
    · grind [Multiset.toFinset_cons]
    · simp [Finset.mem_erase.mp hj]
  let c := (m.map (· !)).prod * (m.count a)! * rest
  have hm0 : m.bell * c = m.sum ! := by
    have hsplit : (m.count a)! * rest = ∏ j ∈ m.toFinset.erase 0, (m.count j)! := by
      by_cases hmem : a ∈ m.toFinset.erase 0
      · rw [← Finset.mul_prod_erase _ _ hmem]
      · have hcount : m.count a = 0 := by grind [Multiset.count_eq_zero_of_notMem]
        simp [rest, Finset.erase_eq_of_notMem hmem, hcount]
    simpa [c, hsplit, mul_assoc] using Multiset.bell_mul_eq m
  have hm : m.sum ! * a ! = m.bell * a ! * c := by grind
  have hc : 0 < a ! * c := Nat.mul_pos (by positivity) <|
    Nat.mul_pos (by simp [Nat.factorial_pos]) (by positivity)
  apply Nat.eq_of_mul_eq_mul_right hc
  calc
    _ = (m.sum + a)! := by
      have hq := Multiset.bell_mul_eq (a ::ₘ m)
      rw [← Finset.mul_prod_erase _ _ (a := a) (by simp [*]), ← hrest] at hq
      simpa [c, Nat.factorial_succ, add_comm, mul_assoc, mul_left_comm] using hq
    _ = ((m.sum + a).choose a * m.bell) * (a ! * c) := by
      simp [← Nat.add_choose_mul_factorial_mul_factorial, mul_assoc, hm]

end Multiset

namespace Finpartition

variable {α : Type*} [DecidableEq α]

/-- Removing a nonempty block `B` from the partitions of `s` that contain it, with block sizes
`#B ::ₘ m`, is a bijection onto the partitions of `s \ B` with block sizes `m`. -/
private theorem card_filter_mem_parts_map_card_cons {s B : Finset α} (hBs : B ⊆ s)
    (hB : B.Nonempty) (m : Multiset ℕ) :
    #{P : Finpartition s | B ∈ P.parts ∧ P.parts.val.map card = #B ::ₘ m} =
      #{Q : Finpartition (s \ B) | Q.parts.val.map card = m} := by
  have hdisj : Disjoint (s \ B) B := sdiff_disjoint
  have hsup : s \ B ⊔ B = s := sdiff_union_of_subset hBs
  have hdisj' : Disjoint B (s \ B) := disjoint_sdiff
  have hsup' : B ⊔ (s \ B) = s := union_sdiff_of_subset hBs
  have hnot (Q : Finpartition (s \ B)) : B ∉ Q.parts := fun h =>
    hB.ne_empty (hdisj.symm.eq_bot_of_le (Q.le h))
  refine card_nbij' (fun P => P.restrict sdiff_subset)
    (fun Q => Q.extend hB.ne_empty hdisj hsup) ?_ ?_ ?_ ?_
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP ⊢
    rw [parts_restrict_of_disjoint_sup hP.1 hdisj' hsup']
    rw [← insert_erase hP.1, insert_val_of_notMem (notMem_erase _ _), Multiset.map_cons] at hP
    exact (Multiset.cons_inj_right _).1 hP.2
  · intro Q hQ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hQ ⊢
    rw [extend_parts, insert_val_of_notMem (hnot Q), Multiset.map_cons, hQ]
    exact ⟨mem_insert_self _ _, rfl⟩
  · intro P hP
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP
    ext C
    rw [extend_parts, parts_restrict_of_disjoint_sup hP.1 hdisj' hsup', insert_erase hP.1]
  · intro Q _
    exact restrict_extend Q hB.ne_empty hdisj hsup

/-- **Partitions with given block sizes.** If `m` is a multiset of positive integers with sum
`#s`, then the finite set `s` has exactly `Multiset.bell m` partitions whose multiset of block
sizes is `m`. -/
theorem card_filter_map_card_parts_eq_bell (s : Finset α) {m : Multiset ℕ} (hm : 0 ∉ m)
    (hs : m.sum = #s) : #{P : Finpartition s | P.parts.val.map card = m} = m.bell := by
  induction m using Multiset.induction_on generalizing s with
  | empty =>
    obtain rfl : s = ∅ := card_eq_zero.1 (by simpa using hs.symm)
    -- The empty set has exactly one partition, with no blocks.
    have hP (P : Finpartition (∅ : Finset α)) : P.parts = ∅ := parts_eq_empty_iff.2 rfl
    rw [Multiset.bell_zero, filter_true_of_mem fun P _ => by simp [hP], card_univ]
    exact Fintype.card_eq_one_iff.2 ⟨⊥, fun P => Finpartition.ext (by rw [hP, hP])⟩
  | cons a m ih =>
    have ha : a ≠ 0 := fun h => hm (h ▸ Multiset.mem_cons_self _ _)
    have hm' : 0 ∉ m := fun h => hm (Multiset.mem_cons_of_mem h)
    rw [Multiset.sum_cons] at hs
    set T : Finset (Finpartition s) := {P | P.parts.val.map card = a ::ₘ m}
    -- Count the pairs `(P, B)` of a partition `P ∈ T` and a block `B ∈ P.parts` of size `a`.
    have hcount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := T) (t := s.powersetCard a) (r := fun P B => B ∈ P.parts)
    -- Each partition in `T` has `count a (a ::ₘ m)` blocks of size `a`.
    have habove : ∀ P ∈ T, #((s.powersetCard a).bipartiteAbove (fun P B => B ∈ P.parts) P) =
        (a ::ₘ m).count a := by
      intro P hP
      rw [(mem_filter.1 hP).2.symm, Multiset.count_map, ← filter_val, ← card_def]
      congr 1
      ext B
      simp only [bipartiteAbove, mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2.symm⟩, fun h => ⟨⟨P.le h.1, h.2.symm⟩, h.1⟩⟩
    -- Each `a`-element subset `B` of `s` is a block of `m.bell` partitions in `T`.
    have hbelow : ∀ B ∈ s.powersetCard a,
        #(T.bipartiteBelow (fun P B => B ∈ P.parts) B) = m.bell := by
      intro B hB
      obtain ⟨hBs, hBa⟩ := mem_powersetCard.1 hB
      have hBne : B.Nonempty := card_pos.1 (hBa ▸ Nat.pos_of_ne_zero ha)
      rw [← ih (s \ B) hm' (by rw [card_sdiff_of_subset hBs]; omega),
        ← card_filter_mem_parts_map_card_cons hBs hBne m, hBa]
      congr 1
      ext P
      simp [bipartiteBelow, T, and_comm]
    rw [sum_congr rfl habove, sum_congr rfl hbelow, sum_const, sum_const, card_powersetCard,
      smul_eq_mul, smul_eq_mul, ← hs, add_comm a, ← Multiset.bell_cons_mul_count m ha,
      mul_comm] at hcount
    exact Nat.eq_of_mul_eq_mul_right
      (Multiset.count_pos.2 (Multiset.mem_cons_self _ _)) (by linarith)

end Finpartition
