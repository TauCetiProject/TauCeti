/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.IntervalSucc

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Basic results about finite ordinal types

This file collects elementary facts about finite ordinal types, including the classification of
permutations of `Fin 2`, the consecutive pair `(castSucc i, succ i)` that is the extreme pair
`(0, n)` of `Fin (n + 1)`, sums of indices and of reversed indices, indicator sums indexed by
`Fin n`, the final value of a partial product, sums of families vanishing beyond an index, and the
cyclic index arithmetic of `Fin 3`.

`Fintype.sum_ite_eq` evaluates a sum whose indicator compares two elements of the index type.
When the comparison is instead between a natural number and the `Fin.val` of the index — as it is
whenever a family is indexed by `ℕ` and summed over `Fin n` — the index may fall outside the
range, so the value is a `dite` rather than a plain application.

## Main results

* `Equiv.Perm.eq_one_or_swap_fin_two` and `Equiv.Perm.univ_fin_two`: every permutation of
  `Fin 2` is the identity or the transposition, and these form the set of all permutations;
  so a function of a pair that is invariant under the swap is invariant under every permutation
  (`Equiv.Perm.apply_comp_fin_two`).
* `TauCeti.forall_cons_swap_eq_zero_iff`: vanishing of the final coordinates after swapping
  coordinate zero with coordinate `d` in a vector built with `Fin.cons`.
* `Fin.sum_univ_eq_sum_castLE_add`: a sum over `Fin n` of a family vanishing beyond `i`
  splits as its sum over the first `i` indices plus its value at `i`.
* `Fin.rev_finRotate_rev` and `Fin.rev_finRotate_symm`: reversal carries forward rotation to
  backward rotation and conversely.
* `Fin.finRotate_rev_finRotate_rev`: negation modulo `n`, written as `i ↦ finRotate n i.rev`, is
  an involution.
* `Fin.finRotate_neg_finRotate`: negation modulo `n` reverses the rotation, `-(i + 1) + 1 = -i`.
* `Fin.coe_finRotate_pow`: a power of the rotation `finRotate n` adds its exponent modulo `n`;
  `Fin.coe_finRotate_of_add_one_lt` is the step away from the last index, where no wrapping occurs.
* `Fin.finRotate_pow_apply_zero`: the `k`-th power of `finRotate (n + 1)` sends `0` to `k`.
* `Fin.coe_finRotate_eq_ite`: the value of `finRotate n` on any `Fin n`, with wrap-around
  determined by whether the index plus one equals `n`.
* `Fin.finCongr_finRotate`: transport along an equality of lengths commutes with rotation.
* `Fin.finRotate_ofNat`: reading natural times modulo `k`, `finRotate k` moves to the next time;
  `Fin.image_range_ofNat_eq_image_univ`: at least `k` consecutive times visit every entry of a
  tuple of length `k`.
* `Finset.sum_range_const_sub_succ`: the sum of a reversed initial segment of natural numbers.
* `Finset.card_filter_castSucc_lt_succ`: counting the elements of a set of indices below `i.succ`
  rather than `i.castSucc` adds `1` exactly when `i` belongs to it.
* `Fin.notMem_map_castLEEmb`, `Fin.card_insert_map_castLEEmb`,
  `Fin.card_filter_castSucc_lt_insert_max_eq_succ_iff`,
  `Fin.card_filter_castSucc_lt_insert_max_of_le`, and
  `Fin.card_filter_castSucc_lt_insert_max_last`: membership and cut-set block cardinality lemmas
  when inserting a maximum cut `j : Fin n` above `t : Finset (Fin j.val)`.
* `Finset.card_filter_val_lt_le`: at most `j` indices have value below `j`.
* `Fin.sum_val_eq_choose_two`: the sum of the values of `Fin n` is `n.choose 2`.
* `Fin.sum_rev_castLE`: the sum of the values of a reversed embedded finite ordinal.
* `Fin.castLE_last`: the last index of an initial segment embeds as the specified endpoint.
* `Fin.castAdd_ne_natAdd`, `Fin.natAdd_ne_castAdd`: the first `m` and the last `n` indices of
  `Fin (m + n)` are distinct.
* `Fin.natAdd_comp_finProdFinEquiv_injective`: listing `Fin n × Fin k` as `Fin (n * k)` after
  the first `m` indices is injective.
* `Fin.map_partialProd`, `Fin.comp_partialProd`: applying a monoid homomorphism entrywise commutes
  with `Fin.partialProd` (`Fin.map_partialSum` and `Fin.comp_partialSum` for `Fin.partialSum`).
* `Fin.forall_eq_prod_Iio_iff`, `Fin.forall_eq_sum_Iio_iff`: a family on `Fin k` is the family of
  partial products (sums) over `Finset.Iio` of `f` exactly when it starts at `1` (`0`) and each
  step multiplies by (adds) the corresponding value of `f`.
* `Fin.partialProd_last_eq_mul_tail`, `Fin.partialProd_last_eq_init_mul`: the final partial
  product of a tuple in a monoid, split at its first or its last entry.
* `Fin.castSucc_add_one_of_ne_last`, `Fin.castSucc_sub_one_of_ne_zero`: how `Fin.castSucc`
  interacts with the cyclic successor and predecessor.
* `Fin.castSucc_last_add_one`: adding one to the penultimate index gives the last index.
* `Fin.zero_sub_one_eq_last`: subtracting one from `0` gives the last index.
* `Fin.succ_sub_one_eq_castSucc`: subtracting one from `i.succ` gives `i.castSucc`.
* `Fin.eq_castSucc_last_or_eq_last`: an index `≥ n` of `Fin (n + 2)` is the penultimate or the
  last one.
* `Fin.exists_succ_succ_eq`: the indices `> 1` of `Fin (n + 2)` are the double successors.
* `Fin.exists_orderHom_succAbove_eq`: each `l.succAbove` has a monotone retraction on the
  indices different from `l`.
* `Fin.last_ne_zero`, `Fin.castSucc_last_ne_zero`, `Fin.castSucc_last_ne_one`, `Fin.last_ne_one`:
  the last and penultimate indices differ from `0` and `1` in the nondegenerate cases.
* `Fin.sum_univ_eq_zero_add_last_add_sum_erase`: a sum over `Fin (n + 1)` with its first and last
  summands split off.
* `Fin.natCast_ne_zero`: the cast of a natural number `0 < a < n` to `Fin n` (under
  `open Fin.NatCast`) is nonzero.
* `Fin.val_one_of_two_le`: the element `1` of `Fin m` has value `1` once `2 ≤ m`.
* `Fin.two_mul_val_lt_two_mul_add_one` and `Fin.two_mul_val_add_one_lt_two_mul_add_one`: the
  indices `2 * k` and `2 * k + 1`, for `k : Fin ℓ`, lie in `Fin (2 * ℓ + 1)`.
* `Fin.insertNth_insertNth`: two insertions into a tuple commute, up to reindexing by `succAbove`
  and `predAbove`; the dual of Mathlib's `Fin.removeNth_removeNth_eq_swap`.
* `Fin.insertNth_append_castAdd` and `Fin.insertNth_append_natAdd`: insertion into either block
  of an appended tuple, used to compute faces of cross products of cubes.
* `Fin.predAbove_succ_succAbove`: `Fin.predAbove p` inverts `p.succ.succAbove`, the
  counterpart of Mathlib's `Fin.predAbove_succAbove` for `p.castSucc.succAbove`.
* `Fin.val_succAbove`: the value of `p.succAbove i`, read off the comparison of `i` with `p`.
* `Fin.castSucc_le_succAbove`: `p.succAbove i` lies weakly above `i.castSucc`.
* `Fin.val_predAbove`: the value of `p.predAbove i`, read off the comparison of `i` with `p`.
* `Fin.natAdd_succAbove_castAdd` and `Fin.natAdd_succAbove_natAdd`: skipping a point of the
  second block of `Fin (n + (m + 1))`, on either block.
* `Fin.finRotate_succ_eq_succ_succAbove` and `Fin.finRotate_succ_succAbove_of_ne`: the cyclic
  successor of `Fin (n + 1)` against the embeddings `Fin.succ` and `i.succ.succAbove` of `Fin n`,
  as used when a new entry is inserted into a cyclic sequence.
* `Fin.finRotate_castSucc`: the cyclic successor of a non-last index `i.castSucc` is `i.succ`.
* `Fin.eq_succ_or_eq_castSucc_or_eq_succAbove`: every index of `Fin (n + 1)` is `i.succ`,
  `i.castSucc`, or a value `i.succ.succAbove k` with `k ≠ i`.
* `Fin.ite_even_comp_finRotate_symm`: rotating a tuple of even length alternating between two
  entries swaps the two entries.
* `Fin.succAbove_adjacent_cases`: the positions `p` of `Fin (n + 1)` cyclically adjacent to
  `p.succAbove i`.
* `Fin.swap_castSucc_succ_succAbove`: the transposition of `k.castSucc` and `k.succ` exchanges the
  embeddings of `Fin n` skipping either of them.
* `Fin.card_filter_prod_succAbove`: a count of pairs in `Fin (n + 1)` split at a point in each
  coordinate.
* `Fin.val_orderSucc_of_lt` and `Fin.orderSucc_eq_self_of_not_lt`: the order successor of `Fin n`
  read off the value, below and at the top element.  Mathlib's `Fin.orderSucc_castSucc` and
  `Fin.orderSucc_last` state the same thing in the `castSucc`/`last` normal form; these are the
  versions keyed on the inequality `i + 1 < n`.
* `Fin.insertNth_castAdd_comp_castAdd`, `Fin.insertNth_castAdd_apply_natAdd`,
  `Fin.insertNth_natAdd_apply_castAdd` and `Fin.insertNth_natAdd_comp_natAdd`: the entries of a
  tuple indexed by `Fin ((k + 1) + (l + 1))` after inserting an entry into one of the two blocks.
* `Fin.Ioo_eq_empty_of_le_two` and `Fin.eq_empty_of_subset_Ioo_of_le_two`: open intervals in
  `Fin n`, and hence finsets inside them, are empty when `n ≤ 2`.
* `Fin.partialProd_last_eq_prod_ofFn` and `Fin.partialSum_last_eq_sum_ofFn`: the final partial
  product (sum) is the ordered product (sum) of all the entries, in any monoid.
* `Fin.partialProd_last`: the final partial product is the product of all the entries.
* `Fin.partialSum_last`: the final partial sum is the sum of all the entries.
* `Fin.last_mul_partialProd`: the last entry times the final partial product of the initial
  segment is the product of all the entries of a tuple in a commutative monoid.
* `Fin.apply_last_mul_inv_mul_partialProd_last`: in a group, for a tuple `y` and an element `g`,
  `y (last n) * (g * partialProd y (last (n + 1)))⁻¹ = (g * partialProd (init y) (last n))⁻¹`,
  that is, the last entry of `y` cancels on the left of the inverse of `g` times the final partial
  product.
* `Fin.partialProd_contractNth_castSucc`: multiplying two adjacent entries of a tuple does not
  change its final partial product.
* `Fin.prod_contractNth_castSucc` and `Fin.sum_contractNth_castSucc`: multiplying (adding) two
  adjacent entries of a tuple does not change the product (sum) of all its entries.
* `TauCeti.add_one_ne_self`: adding one in `Fin n` is nontrivial when `2 ≤ n`.
* `TauCeti.add_one_add_one_ne_self`: adding one twice in `Fin n` is nontrivial when `3 ≤ n`;
  `TauCeti.sub_one_ne_self` and `TauCeti.add_one_ne_sub_one` are the companions for subtraction.
* `TauCeti.apply_eq_apply_zero_of_add_one`: a function on `Fin (n + 1)` unchanged by adding one
  is constant.
* `TauCeti.eq_add_one_or_eq_add_two_fin_three`: a distinct index of `Fin 3` is one of the two
  shifts of the other.
* `TauCeti.funext_fin_three`: two functions on `Fin 3` agreeing at an index and at its two shifts
  are equal.
* `TauCeti.add_one_add_one_fin_three`, `TauCeti.add_one_add_two_fin_three`,
  `TauCeti.add_two_add_one_fin_three` and `TauCeti.add_two_add_two_fin_three`: the shifts by `1`
  and `2` compose cyclically in `Fin 3`.
* `TauCeti.sum_fin_three_rotate`: a sum over `Fin 3` read off starting from an arbitrary index.
* `TauCeti.neg_one_pow_val_add_one`: for `n` even, adding one in `Fin n` flips the sign `(-1) ^ ·`
  read off the value.
* `TauCeti.sum_ite_val_add`: a sum against the indicator of `b = k + j` picks out the summand at
  `b - j`, or vanishes when there is no such index.
* `TauCeti.sum_ite_eq_val` and `TauCeti.sum_ite_val_eq`: the case `j = 0`, a sum against the
  indicator of `b = k` picks out the summand at `b`.
* `TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff`: listing blocks consecutively orders their
  entries lexicographically.
* `TauCeti.exists_foldl_eq_of_parent`: a decreasing parent table gives paths from its root.
* `TauCeti.notMem_Ioo_castSucc_succ`: a monotone `Fin` family has no value strictly between
  consecutive entries.
* `TauCeti.twoBlockPartition`, `TauCeti.twoBlockPartition_apply`,
  `TauCeti.card_twoBlockPartition_zero`, and `TauCeti.card_twoBlockPartition_one`: the two-block
  ranking of `Fin m` into sizes `r` and `m - r`.
* `Fin.exists_succ_lt_lt_castSucc`: a `Fin` family in a linear order that starts above a level,
  ends below it and never equals it drops below the level at some step.
* `Antitone.eq_of_mem_Ioo_of_mem_Icc_fin`: for an antitone `Fin` family, the open interval between
  two consecutive values meets the closed interval of no other step.
* `Fin.append_init_castLE`, `Fin.append_init_zero`, `Fin.append_init_last`,
  `Fin.append_init_eq_or_eq`, `Fin.forall_append_init_castSucc_succ`: two chains with a common
  point glue to the chain `Fin.append (Fin.init x₁) x₂`, whose endpoints, points and steps are
  those of the two chains.
* `TauCeti.exists_mem_Icc_castSucc_succ`: consecutive closed intervals cover the interval
  between the first and last values of any `Fin` family with at least two entries.
* `TauCeti.univ_eq_Iic_union_Ici_union_iUnion_Icc_castSucc_succ`: in a linear order, the two outer
  rays of a `Fin` family and the consecutive closed intervals cover the whole order.
* `TauCeti.apply_zero_le_of_forall_mem_range`, `TauCeti.le_apply_last_of_forall_mem_range`: points
  that lie in the range of a monotone `Fin` family lie between its first and last values.
* `TauCeti.apply_fin_eq_of_val_eq`: evaluating a dependent family indexed by `Fin (f i)` at equal
  outer indices and finite ordinals with equal underlying values gives the same value.
-/

public section

namespace Finset

/-- The sum of the first `k` entries of the reversed range `N - 1, ..., 0`. -/
theorem sum_range_const_sub_succ (N k : ℕ) (hk : k ≤ N) :
    Finset.sum (range k) (fun x => N - (x + 1)) =
      k.choose 2 + k * (N - k) := by
  calc
    Finset.sum (range k) (fun x => N - (x + 1)) =
        Finset.sum (range k) (fun x => (N - k) + (k - 1 - x)) := by
      apply sum_congr rfl
      intro x hx
      have hxk := mem_range.mp hx
      omega
    _ = k * (N - k) + Finset.sum (range k) (fun x => k - 1 - x) := by
      rw [sum_add_distrib]
      simp
    _ = k * (N - k) + Finset.sum (range k) (fun x => x) := by
      rw [sum_range_reflect (fun x => x) k]
    _ = k.choose 2 + k * (N - k) := by
      rw [sum_range_id, Nat.choose_two_right]
      omega

/-- Counting the elements of `S` below `i.succ` adds `1` to those below `i.castSucc` when
`i ∈ S`. -/
theorem card_filter_castSucc_lt_succ {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    #{s ∈ S | s.castSucc < i.succ} =
      #{s ∈ S | s.castSucc < i.castSucc} + if i ∈ S then 1 else 0 := by
  have h : ({s ∈ S | s.castSucc < i.succ} : Finset (Fin n)) =
      {s ∈ S | s.castSucc < i.castSucc} ∪ {s ∈ S | s = i} := by
    ext s
    simp only [mem_filter, mem_union, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff,
      le_iff_lt_or_eq]
    tauto
  rw [h, card_union_of_disjoint (disjoint_filter.mpr fun s _ h h' ↦ by simp [h'] at h)]
  split_ifs with hi <;> simp [filter_eq', hi]

/-- At most `j` elements of a set of indices have value below `j`. -/
theorem card_filter_val_lt_le {n : ℕ} (S : Finset (Fin n)) (j : ℕ) : #{s ∈ S | s.val < j} ≤ j :=
  calc #{s ∈ S | s.val < j} ≤ #{s : Fin n | s.val < j} :=
        card_le_card (filter_subset_filter _ (subset_univ S))
    _ = min n j := Fin.card_filter_val_lt
    _ ≤ j := min_le_right n j

end Finset

namespace Fin

/-- An index `j : Fin n` does not lie in the image of any `t : Finset (Fin j.val)` under
`Fin.castLEEmb j.isLt.le`. -/
theorem notMem_map_castLEEmb {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    j ∉ t.map (Fin.castLEEmb j.isLt.le) := by
  intro h
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
  exact absurd (congrArg Fin.val hy) (Nat.ne_of_lt y.isLt)

/-- Inserting `j : Fin n` into `t.map (Fin.castLEEmb j.isLt.le)` increases the cardinality of `t`
by `1`. -/
@[simp]
theorem card_insert_map_castLEEmb {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    (insert j (t.map (Fin.castLEEmb j.isLt.le))).card = t.card + 1 := by
  rw [Finset.card_insert_of_notMem (j.notMem_map_castLEEmb t), Finset.card_map]

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, an index `i : Fin (n + 1)` has all
`t.card + 1` cuts of `s` strictly below it if and only if `j.castSucc < i`. -/
theorem card_filter_castSucc_lt_insert_max_eq_succ_iff {n : ℕ} (j : Fin n)
    (t : Finset (Fin j.val)) (i : Fin (n + 1)) :
    ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = t.card + 1 ↔
      j.castSucc < i := by
  set s : Finset (Fin n) := insert j (t.map (Fin.castLEEmb j.isLt.le))
  refine ⟨fun hi ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra h
    have hj : j ∉ s.filter (·.castSucc < i) := fun hm ↦ h (Finset.mem_filter.mp hm).2
    have hsub : s.filter (·.castSucc < i) ⊆ s.erase j :=
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.erase_insert (j.notMem_map_castLEEmb t), Finset.card_map] at hle
    omega
  · have hall : s.filter (·.castSucc < i) = s := Finset.filter_true_of_mem fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hgt
      · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'
        exact lt_trans (Fin.lt_def.mpr (by simp)) hgt
    rw [hall, j.card_insert_map_castLEEmb]

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))` and any block index `a ≤ t.card`, the
`a`-th cut-set block `{i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = a}` has the same
cardinality as the `a`-th cut-set block of `t` in `Fin (j.val + 1)`. -/
@[simp]
theorem card_filter_castSucc_lt_insert_max_of_le {n : ℕ} (j : Fin n) (t : Finset (Fin j.val))
    {a : ℕ} (ha : a ≤ t.card) :
    Fintype.card {i : Fin (n + 1) //
        ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = a} =
      Fintype.card {i : Fin (j.val + 1) // (t.filter (·.castSucc < i)).card = a} := by
  set s : Finset (Fin n) := insert j (t.map (Fin.castLEEmb j.isLt.le))
  -- For `i ≤ j`, `j.castSucc` is not `< i`, so `s` and `t` have the same cuts below `i`.
  have hcount_le (i : Fin (j.val + 1)) :
      (s.filter (·.castSucc < Fin.castLE (Nat.succ_le_succ j.isLt.le) i)).card =
        (t.filter (·.castSucc < i)).card := by
    rw [← Finset.card_map (Fin.castLEEmb j.isLt.le)]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply, s]
    exact ⟨fun ⟨hx, hxi⟩ ↦ hx.elim
      (fun h ↦ absurd (h ▸ hxi) (not_lt_of_ge (Nat.le_of_lt_succ i.isLt)))
      (fun ⟨y, hyt, hyx⟩ ↦ ⟨y, ⟨hyt, by subst hyx; exact hxi⟩, hyx⟩),
      fun ⟨y, ⟨hyt, hyi⟩, hyx⟩ ↦ ⟨Or.inr ⟨y, hyt, hyx⟩, by subst hyx; exact hyi⟩⟩
  -- For `i > j`, `card_filter_castSucc_lt_insert_max_eq_succ_iff` gives `t.card + 1`,
  -- contradicting `ha`.
  have hlt_of_le (i : Fin (n + 1)) (hi : (s.filter (·.castSucc < i)).card = a) :
      i.val < j.val + 1 := by
    by_contra h
    have hgt : j.castSucc < i := Fin.lt_def.mpr (by dsimp; omega)
    have hsucc : (s.filter (·.castSucc < i)).card = t.card + 1 :=
      (j.card_filter_castSucc_lt_insert_max_eq_succ_iff t i).mpr hgt
    omega
  symm
  refine Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ ⟨Fin.castLE (Nat.succ_le_succ j.isLt.le) i,
        (hcount_le i).trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i.val, hlt_of_le i hi⟩,
        (hcount_le ⟨i.val, hlt_of_le i hi⟩).symm.trans (by
          have : Fin.castLE (Nat.succ_le_succ j.isLt.le) ⟨i.val, hlt_of_le i hi⟩ = i :=
            Fin.ext (by simp)
          exact this.symm ▸ hi)⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp))
      right_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp)) }

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, the last cut-set block
`{i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = t.card + 1}` consists of the indices
strictly above `j`, and thus has cardinality `n - j.val`. -/
@[simp]
theorem card_filter_castSucc_lt_insert_max_last {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    Fintype.card {i : Fin (n + 1) //
        ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card =
          t.card + 1} =
      n - j.val := by
  symm
  refine (Fintype.card_fin (n - j.val)).symm.trans <| Fintype.card_congr
    { toFun := fun r ↦ ⟨⟨r.val + j.val + 1, by omega⟩,
        (j.card_filter_castSucc_lt_insert_max_eq_succ_iff t _).mpr
          (Fin.lt_def.mpr (by dsimp; omega))⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i.val - (j.val + 1), by
        have : j.val < i.val := (j.card_filter_castSucc_lt_insert_max_eq_succ_iff t i).mp hi
        omega⟩
      left_inv := fun r ↦ Fin.ext (by dsimp; omega)
      right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
        have : j.val < i.val := (j.card_filter_castSucc_lt_insert_max_eq_succ_iff t i).mp hi
        dsimp; omega)) }

/-- Two consecutive indices `castSucc i < succ i` of `Fin (n + 1)` are the extreme pair `(0, n)`
only when `n = 1`. -/
theorem castSucc_eq_zero_and_succ_eq_last_iff {n : ℕ} (i : Fin n) :
    i.castSucc = 0 ∧ i.succ = last n ↔ n = 1 := by
  rw [Fin.ext_iff, Fin.ext_iff, val_castSucc, val_zero, val_succ, val_last]
  have := i.isLt
  constructor <;> intro h <;> omega

/-- For `n ≥ 2`, two consecutive indices `castSucc i < succ i` of `Fin (n + 1)` are never the
extreme pair `(0, n)`. -/
theorem not_castSucc_eq_zero_and_succ_eq_last {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ¬ (i.castSucc = 0 ∧ i.succ = last n) :=
  mt (castSucc_eq_zero_and_succ_eq_last_iff i).1 (by omega)

/-- In `Fin n`, `i + 1 = 0` exactly when `i` is the last index. -/
theorem add_one_eq_zero_iff {n : ℕ} [NeZero n] (i : Fin n) :
    i + 1 = 0 ↔ (i : ℕ) + 1 = n := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_zero, Fin.val_one']
  rcases (Nat.succ_le_of_lt i.isLt).lt_or_eq with h | h
  · rw [Nat.add_mod_mod, Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.add_mod_mod, show (i : ℕ) + 1 = n from h, Nat.mod_self]
    simp

/-- The last index of the initial segment ending at `i` embeds as `i`. -/
theorem castLE_last {n : ℕ} (i : Fin (n + 1)) :
    castLE (Nat.succ_le_iff.mpr i.isLt) (last i.val) = i := by
  rfl

/-- The first `m` indices of `Fin (m + n)` are distinct from the last `n`. -/
@[simp]
theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) : castAdd n i ≠ natAdd m j := by
  simp only [ne_eq, Fin.ext_iff, val_castAdd, val_natAdd]
  omega

/-- The last `n` indices of `Fin (m + n)` are distinct from the first `m`. -/
@[simp]
theorem natAdd_ne_castAdd {m n : ℕ} (i : Fin m) (j : Fin n) : natAdd m j ≠ castAdd n i :=
  (castAdd_ne_natAdd i j).symm

/-- Listing the pairs of `Fin n × Fin k` as `Fin (n * k)` after the first `m` indices of
`Fin (m + n * k)` is injective. -/
theorem natAdd_comp_finProdFinEquiv_injective {m n k : ℕ} :
    Function.Injective fun l : Fin n × Fin k ↦ natAdd m (finProdFinEquiv l) :=
  (natAdd_injective _ _).comp finProdFinEquiv.injective

/-- The sum of the positions `0, 1, …, n - 1` is `n.choose 2`. -/
theorem sum_val_eq_choose_two (n : ℕ) : ∑ i : Fin n, (i : ℕ) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]

/-- The sum of the values in the first `k` positions of the reversed finite ordinal `Fin N`. -/
theorem sum_rev_castLE (N k : ℕ) (hk : k ≤ N) :
    (∑ i : Fin k, (rev (castLE hk i) : ℕ)) =
      k.choose 2 + k * (N - k) := by
  rw [Finset.sum_fin_eq_sum_range]
  simp only [rev, castLE]
  calc
    Finset.sum (Finset.range k)
        (fun x => if h : x < k then N - (x + 1) else 0) =
        Finset.sum (Finset.range k) (fun x => N - (x + 1)) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.mem_range.mp hx]
    _ = _ := Finset.sum_range_const_sub_succ N k hk

/-- The Casimir-type sum of the shifted coordinates `b i + 1/2` is the sum for the unshifted
coordinates `b i` plus a constant independent of `b`. -/
theorem sum_shift_mul_eq {K : Type*} [Field K] [NeZero (2 : K)] {N : ℕ} (b : Fin N → K) :
    (∑ i : Fin N, (b i + (2 : K)⁻¹) *
      (b i + (2 : K)⁻¹ + (N : K) - 1 - 2 * (i : K))) =
      (∑ i : Fin N, b i * (b i + (N : K) - 2 * (i : K))) +
        ∑ i : Fin N, ((N : K) / 2 - 1 / 4 - (i : K)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne 2)
  have h4 : (4 : K)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← mul_inv]
    norm_num
  rw [one_div, h4]
  linear_combination (b i - (i : K) + 2⁻¹) * h2

/-- The final partial product is the ordered product of all the entries. -/
@[to_additive /-- The final partial sum is the ordered sum of all the entries. -/]
theorem partialProd_last_eq_prod_ofFn {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) :
    partialProd f (last n) = (List.ofFn f).prod := by
  rw [partialProd, val_last, (List.take_eq_self_iff _).mpr (by simp)]

/-- The final partial product is the product of all the entries. -/
@[to_additive /-- The final partial sum is the sum of all the entries. -/]
theorem partialProd_last {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    partialProd f (last n) = ∏ i, f i := by
  rw [partialProd_last_eq_prod_ofFn, prod_ofFn]

/-- The partial product up to the `i`-th entry is the product of the entries of index less than
`i`. -/
@[to_additive /-- The partial sum up to the `i`-th entry is the sum of the entries of index less
than `i`. -/]
theorem partialProd_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M)
    (i : Fin (n + 1)) : partialProd f i.castSucc = ∏ k < i, f k := by
  rw [partialProd, val_castSucc, List.prod_take_ofFn]
  congr 1
  ext k
  simp

/-- The last entry times the preceding partial product is the product of all entries. -/
theorem last_mul_partialProd {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    f (last n) * partialProd (init f) (last n) = ∏ i, f i := by
  rw [mul_comm, partialProd_last, init_def, ← prod_univ_castSucc f]

/-- Multiplying two adjacent entries of a tuple does not change the product of all its
entries. -/
@[to_additive (attr := simp)
  /-- Adding two adjacent entries of a tuple does not change the sum of all its entries. -/]
theorem prod_contractNth_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (j : Fin (n + 1))
    (g : Fin (n + 2) → M) : ∏ k, contractNth j.castSucc (· * ·) g k = ∏ k, g k := by
  have hlast : j.castSucc.succ.succAbove (last (n + 1)) = last (n + 2) :=
    succAbove_of_le_castSucc _ _ (by simp [le_def]; omega)
  rw [← partialProd_last, ← partialProd_last, partialProd_contractNth, Function.comp_apply,
    hlast]

/-- The final partial product of a tuple is its first entry times the final partial product of
its tail. -/
theorem partialProd_last_eq_mul_tail {M : Type*} [Monoid M] {n : ℕ} (y : Fin (n + 1) → M) :
    partialProd y (last (n + 1)) = y 0 * partialProd (fun i ↦ y i.succ) (last n) := by
  rw [← succ_last, partialProd_succ']
  rfl

/-- The final partial product of a tuple is the final partial product of its initial segment
times its last entry. -/
theorem partialProd_last_eq_init_mul {M : Type*} [Monoid M] {n : ℕ} (y : Fin (n + 1) → M) :
    partialProd y (last (n + 1)) = partialProd (init y) (last n) * y (last n) := by
  rw [← succ_last, partialProd_succ, partialProd_init]

/-- The last entry of a tuple cancels against the inverse of `g` times the final partial
product. -/
theorem apply_last_mul_inv_mul_partialProd_last {G : Type*} [Group G] {n : ℕ}
    (y : Fin (n + 1) → G) (g : G) :
    y (last n) * (g * partialProd y (last (n + 1)))⁻¹ =
      (g * partialProd (init y) (last n))⁻¹ := by
  rw [partialProd_last_eq_init_mul, ← mul_assoc, mul_inv_rev, mul_inv_cancel_left]

/-- Multiplying two adjacent entries of a tuple does not change its final partial product. -/
theorem partialProd_contractNth_castSucc {M : Type*} [Monoid M] {n : ℕ} (j : Fin n)
    (y : Fin (n + 1) → M) :
    partialProd (contractNth j.castSucc (· * ·) y) (last n) = partialProd y (last (n + 1)) := by
  rw [partialProd_contractNth, Function.comp_apply, succAbove_of_le_castSucc, succ_last]
  simp [le_def]

/-- Applying a monoid homomorphism to a partial product applies it to each entry. -/
@[to_additive /-- Applying an additive monoid homomorphism to a partial sum applies it to each
entry. -/]
theorem map_partialProd {G H F : Type*} [Monoid G] [Monoid H] [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) {n : ℕ} (x : Fin n → G) (i : Fin (n + 1)) :
    φ (partialProd x i) = partialProd (φ ∘ x) i := by
  simp [partialProd, map_list_prod, List.map_take, List.map_ofFn]

/-- Composing a monoid homomorphism with `Fin.partialProd` applies it entrywise. -/
@[to_additive /-- Composing an additive monoid homomorphism with `Fin.partialSum` applies it
entrywise. -/]
theorem comp_partialProd {G H F : Type*} [Monoid G] [Monoid H] [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) {n : ℕ} (x : Fin n → G) :
    φ ∘ partialProd x = partialProd (φ ∘ x) :=
  funext (map_partialProd φ x)

/-- A product over `Fin n` of a family equal to `1` beyond `i` is its product over the first
`i` indices times its value at `i`. -/
@[to_additive /-- A sum over `Fin n` of a family vanishing beyond `i` is its sum over the
first `i` indices plus its value at `i`. -/]
theorem prod_univ_eq_prod_castLE_mul {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n)
    (f : Fin n → M) (hf : ∀ j, i < j → f j = 1) :
    ∏ j, f j = (∏ j : Fin i, f (castLE i.is_lt.le j)) * f i := by
  have hIio : Finset.univ.map (castLEEmb i.is_lt.le) = Finset.Iio i := by
    simp [← Finset.coe_inj, Set.Iio_def]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.Iic i))
      fun j _ hj => hf j (by simpa using hj),
    ← Finset.insert_Iio, Finset.prod_insert Finset.notMem_Iio_self, mul_comm, ← hIio,
    Finset.prod_map]
  simp only [castLEEmb_apply]

/-- A family on `Fin k` is the family of partial products over `Finset.Iio` of `f` exactly when
it starts at `1` and each successive term is the previous one times the corresponding value
of `f`. -/
@[to_additive /-- A family on `Fin k` is the family of partial sums over `Finset.Iio` of `f`
exactly when it starts at `0` and each successive term is the previous one plus the
corresponding value of `f`. -/]
theorem forall_eq_prod_Iio_iff {M : Type*} [CommMonoid M] {k : ℕ} (s f : Fin k → M) :
    (∀ i, s i = ∏ l ∈ Finset.Iio i, f l) ↔
      (∀ i : Fin k, i.val = 0 → s i = 1) ∧
        ∀ i j : Fin k, j.val = i.val + 1 → s j = s i * f i := by
  have hzero (i : Fin k) (hi : i.val = 0) : Finset.Iio i = ∅ := by
    ext l
    simp [Fin.lt_def, hi]
  have hprod (i j : Fin k) (hij : j.val = i.val + 1) :
      ∏ l ∈ Finset.Iio j, f l = (∏ l ∈ Finset.Iio i, f l) * f i := by
    have hstep : Finset.Iio j = insert i (Finset.Iio i) := by
      ext l
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hstep, Finset.prod_insert Finset.notMem_Iio_self, mul_comm]
  refine ⟨fun h ↦ ⟨fun i hi ↦ by simp [h i, hzero i hi],
    fun i j hij ↦ by rw [h i, h j, hprod i j hij]⟩, fun ⟨h0, hs⟩ ↦ ?_⟩
  rintro ⟨i, hi⟩
  induction i with
  | zero => simp [h0 ⟨0, hi⟩ rfl, hzero ⟨0, hi⟩ rfl]
  | succ i ih =>
    rw [hs ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl, ih (by omega), hprod ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl]

/-- Conjugating forward rotation of a finite ordinal by reversal gives backward rotation. -/
@[simp]
theorem rev_finRotate_rev {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (rev i + 1) = (finRotate n).symm i := by
  cases n with
  | zero => exact elim0 i
  | succ n =>
    rw [finRotate_symm_apply, ← last_sub, ← last_sub]
    have hlast : last n = (-1 : Fin (n + 1)) := by
      apply Fin.ext
      simp
    simp [sub_eq_add_neg, hlast, add_comm, add_left_comm]

/-- Reversal carries backward rotation of a finite ordinal to forward rotation. -/
@[simp]
theorem rev_finRotate_symm {n : ℕ} (i : Fin n) :
    haveI := i.neZero
    rev (i - 1) = finRotate n (rev i) := by
  apply rev_injective
  simp only [rev_rev]
  simpa only [finRotate_apply, finRotate_symm_apply] using (rev_finRotate_rev i).symm

/-- The map `i ↦ finRotate n i.rev`, which is negation modulo `n`, is an involution. -/
theorem finRotate_rev_finRotate_rev {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i.rev).rev = i := by
  cases n with
  | zero => exact elim0 i
  | succ n =>
    have := i.isLt
    ext
    simp only [coe_finRotate, Fin.ext_iff, val_last, val_rev]
    split_ifs <;> omega

/-- Negation modulo `n` reverses the cyclic rotation: `-(i + 1) + 1 = -i`. -/
theorem finRotate_neg_finRotate {n : ℕ} (i : Fin n) : finRotate n (-finRotate n i) = -i := by
  have := i.neZero
  rw [finRotate_apply, finRotate_apply, neg_add, neg_add_cancel_right]

/-- The value of a power of the cyclic permutation `finRotate n`: it adds `k` modulo `n`. -/
theorem coe_finRotate_pow {n : ℕ} (k : ℕ) (c : Fin n) :
    ((finRotate n ^ k) c : ℕ) = (c + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt c.isLt]
  | succ k ih =>
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp c.pos⟩
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, val_add, ih, val_one',
      ← Nat.add_mod, ← add_assoc]

/-- The `k`-th power of the cyclic permutation `finRotate (n + 1)` sends `0` to `k`. -/
@[simp]
theorem finRotate_pow_apply_zero {n : ℕ} (k : Fin (n + 1)) :
    (finRotate (n + 1) ^ (k : ℕ)) 0 = k := by
  ext
  rw [coe_finRotate_pow, val_zero, zero_add, Nat.mod_eq_of_lt k.isLt]

/-- Away from the last index, the cyclic permutation `finRotate n` adds one without wrapping
around. -/
theorem coe_finRotate_of_add_one_lt {n : ℕ} {i : Fin n} (h : (i : ℕ) + 1 < n) :
    (finRotate n i : ℕ) = i + 1 := by
  have := coe_finRotate_pow 1 i
  rwa [pow_one, Nat.mod_eq_of_lt h] at this

/-- The cyclic rotation `finRotate n` adds one to the value of an index, except that it sends the
last index `n - 1` to `0`. -/
theorem coe_finRotate_eq_ite {n : ℕ} (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    simp [Fin.ext_iff]

/-- Transport along an equality of lengths commutes with cyclic rotation. -/
theorem finCongr_finRotate {m n : ℕ} (i : Fin m) (h : m = n) :
    finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
  subst h
  rfl

/-- Reading the times `i : ℕ` modulo `k`, the cyclic successor `finRotate k` of the index at time
`i` is the index at time `i + 1`. -/
theorem finRotate_ofNat {k : ℕ} [NeZero k] (i : ℕ) :
    finRotate k (Fin.ofNat k i) = Fin.ofNat k (i + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  simp [finRotate_apply, Fin.ext_iff, Fin.val_add, Fin.ofNat_eq_cast, Nat.add_mod]

/-- Reading a tuple of length `k` along at least `k` consecutive times modulo `k` visits exactly
the entries of the tuple. -/
theorem image_range_ofNat_eq_image_univ {α : Type*} [DecidableEq α] {k m : ℕ} [NeZero k]
    (w : Fin k → α) (hkm : k ≤ m) :
    (Finset.range m).image (fun i => w (Fin.ofNat k i)) = Finset.univ.image w := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · rintro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr (by omega), by simp⟩

/-- Collapsing the hole opened immediately after `p` back onto `p` inverts the embedding
`p.succ.succAbove`. -/
@[simp]
theorem predAbove_succ_succAbove {n : ℕ} (p i : Fin n) : p.predAbove (p.succ.succAbove i) = i := by
  rcases le_or_gt i p with h | h
  · rw [succAbove_succ_of_le _ _ h, predAbove_castSucc_of_le _ _ h]
  · rw [succAbove_succ_of_lt _ _ h, predAbove_succ_of_le _ _ h.le]

/-- The value of `p.succAbove i`: the value of `i` below `p`, and one more from `p` on. -/
theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  unfold succAbove
  split_ifs <;> simp_all [lt_def]

/-- `p.succAbove i` lies weakly above `i.castSucc`. -/
theorem castSucc_le_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    i.castSucc ≤ p.succAbove i := by
  rw [succAbove]
  split_ifs
  · exact le_rfl
  · exact castSucc_le_succ i

/-- The value of `p.predAbove i`: the value of `i` up to `p`, and one less above `p`. -/
theorem val_predAbove {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else (i : ℕ) := by
  rcases lt_or_ge p.castSucc i with h | h
  · rw [predAbove_of_castSucc_lt _ _ h]
    rw [lt_def, val_castSucc] at h
    simp [h]
  · rw [predAbove_of_le_castSucc _ _ h]
    rw [le_def, val_castSucc] at h
    simp [h]

/-- Skipping a point of the second block of `Fin (n + (m + 1))` fixes the first block. -/
@[simp]
theorem natAdd_succAbove_castAdd {n m : ℕ} (j : Fin (m + 1)) (k : Fin n) :
    (natAdd n j).succAbove (castAdd m k) = castAdd (m + 1) k := by
  ext
  simp only [val_succAbove, val_castAdd, val_natAdd]
  have := k.isLt
  split_ifs <;> omega

/-- Skipping a point of the second block of `Fin (n + (m + 1))` is skipping it in that block. -/
@[simp]
theorem natAdd_succAbove_natAdd {n m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    (natAdd n j).succAbove (natAdd n i) = natAdd n (j.succAbove i) := by
  ext
  simp only [val_succAbove, val_natAdd]
  split_ifs <;> omega

/-- The cyclic successor of `i.succ` in `Fin (n + 1)` is the cyclic successor of `i` in `Fin n`,
read through the embedding `i.succ.succAbove` that skips `i.succ`. -/
theorem finRotate_succ_eq_succ_succAbove {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.succ = i.succ.succAbove (finRotate n i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have := i.isLt
  ext
  simp only [succAbove]
  split_ifs <;> simp only [lt_def, val_castSucc, val_succ, coe_finRotate, Fin.ext_iff,
    val_last] at * <;> split_ifs at * <;> omega

/-- Away from `i`, the embedding `i.succ.succAbove : Fin n → Fin (n + 1)`, which skips `i.succ`,
commutes with the cyclic successors. -/
theorem finRotate_succ_succAbove_of_ne {n : ℕ} {i k : Fin n} (hk : k ≠ i) :
    finRotate (n + 1) (i.succ.succAbove k) = i.succ.succAbove (finRotate n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  rw [Ne, Fin.ext_iff] at hk
  have := k.isLt
  have := i.isLt
  ext
  simp only [succAbove]
  split_ifs <;> simp only [lt_def, val_castSucc, val_succ, coe_finRotate, Fin.ext_iff,
    val_last] at * <;> split_ifs at * <;> omega

/-- The cyclic successor of a non-last index `i.castSucc` of `Fin (n + 1)` is `i.succ`. -/
theorem finRotate_castSucc {n : ℕ} (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

/-- The inverse cyclic rotation sends `k.succ` to `k.castSucc`. -/
theorem finRotate_symm_succ {m : ℕ} (k : Fin m) :
    (finRotate (m + 1)).symm k.succ = k.castSucc :=
  (finRotate _).symm_apply_eq.mpr (finRotate_castSucc k).symm

/-- The inverse cyclic rotation sends `0` to `Fin.last m`. -/
theorem finRotate_symm_zero {m : ℕ} : (finRotate (m + 1)).symm 0 = last m :=
  (finRotate _).symm_apply_eq.mpr finRotate_last.symm

/-- An index of `Fin (n + 1)` is `i.succ`, `i.castSucc`, or `i.succ.succAbove k` for some
`k ≠ i`: the skipped index `i.succ`, its predecessor `i.castSucc = i.succ.succAbove i`, and the
values of `i.succ.succAbove` away from `i`. -/
theorem eq_succ_or_eq_castSucc_or_eq_succAbove {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    j = i.succ ∨ j = i.castSucc ∨ ∃ k, k ≠ i ∧ j = i.succ.succAbove k := by
  obtain rfl | ⟨k, rfl⟩ := eq_self_or_eq_succAbove i.succ j
  · exact .inl rfl
  by_cases hk : k = i
  · exact .inr (.inl (hk ▸ succAbove_succ_self k))
  · exact .inr (.inr ⟨k, hk, rfl⟩)

/-- Rotating a tuple of even length alternating between two entries swaps the two entries. -/
theorem ite_even_comp_finRotate_symm {α : Type*} {n : ℕ} (hn : Even n) (x y : α) :
    (fun k : Fin n ↦ if Even (k : ℕ) then x else y) ∘ (finRotate n).symm =
      fun k : Fin n ↦ if Even (k : ℕ) then y else x := by
  funext k
  cases n with
  | zero => exact k.elim0
  | succ n =>
    cases k using cases with
    | zero =>
      rw [Function.comp_apply, finRotate_symm_zero]
      simp [Nat.even_add_one.1 hn]
    | succ k =>
      rw [Function.comp_apply, finRotate_symm_succ]
      by_cases hk : Even (k : ℕ) <;> simp [hk, Nat.even_add_one]

/-- A position `p` of `Fin (n + 1)` cyclically adjacent to `p.succAbove i` is `i.castSucc` or
`i.succ`, or wraps around: `p` is last and `p.succAbove i` is `0`, or `p` is `0` and
`p.succAbove i` is last. -/
theorem succAbove_adjacent_cases {n : ℕ} {p : Fin (n + 1)} {i : Fin n}
    (h : finRotate (n + 1) p = p.succAbove i ∨ finRotate (n + 1) (p.succAbove i) = p) :
    p = i.castSucc ∨ p = i.succ ∨ (p = last n ∧ i.castSucc = 0) ∨ (p = 0 ∧ i.succ = last n) := by
  have hv := val_succAbove p i
  have := i.isLt
  simp only [Fin.ext_iff, coe_finRotate, val_last, val_zero, val_castSucc, val_succ] at h hv ⊢
  split_ifs at h hv <;> omega

/-- The transposition of `k.castSucc` and `k.succ` carries the embedding `k.castSucc.succAbove`,
which skips `k.castSucc`, to the embedding `k.succ.succAbove`, which skips `k.succ`. -/
theorem swap_castSucc_succ_succAbove {n : ℕ} (k i : Fin n) :
    Equiv.swap k.castSucc k.succ (k.castSucc.succAbove i) = k.succ.succAbove i := by
  rcases eq_or_ne i k with rfl | hik
  · simp
  have h : k.castSucc.succAbove i = k.succ.succAbove i := by
    ext
    simp only [val_succAbove, val_castSucc, val_succ]
    rw [Ne, Fin.ext_iff] at hik
    split_ifs <;> omega
  rw [h, Equiv.swap_apply_of_ne_of_ne]
  · rw [← succAbove_succ_self]
    exact fun h' ↦ hik (succAbove_right_injective h')
  · rw [← h, ← succAbove_castSucc_self]
    exact fun h' ↦ hik (succAbove_right_injective h')

/-- A count of pairs in `Fin (n + 1)`, split at `a` in the first coordinate and at `b` in the
second: the pair `(a, b)`, the pairs with exactly one coordinate at its split point, and the pairs
embedded by `a.succAbove` and `b.succAbove`. -/
theorem card_filter_prod_succAbove {n : ℕ} (P : Fin (n + 1) × Fin (n + 1) → Prop)
    [DecidablePred P] (a b : Fin (n + 1)) :
    (Finset.univ.filter P).card =
      (if P (a, b) then 1 else 0) +
        (Finset.univ.filter fun j : Fin n => P (a, b.succAbove j)).card +
        (Finset.univ.filter fun i : Fin n => P (a.succAbove i, b)).card +
        (Finset.univ.filter fun p : Fin n × Fin n =>
          P (a.succAbove p.1, b.succAbove p.2)).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [sum_univ_succAbove _ a]
  simp_rw [sum_univ_succAbove _ b]
  rw [Finset.sum_add_distrib, ← add_assoc]

/-- Adding one commutes with `Fin.castSucc` away from the last index. -/
theorem castSucc_add_one_of_ne_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ last n) :
    castSucc (i + 1) = castSucc i + 1 := by
  simp [Fin.ext_iff, val_add_one, hi]

/-- Adding one to the penultimate index gives the last index. -/
theorem castSucc_last_add_one (n : ℕ) : castSucc (last n) + 1 = last (n + 1) :=
  coeSucc_eq_succ.trans (succ_last _)

/-- Subtracting one commutes with `Fin.castSucc` away from `0`. -/
theorem castSucc_sub_one_of_ne_zero {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    castSucc (i - 1) = castSucc i - 1 := by
  simp [Fin.ext_iff, coe_sub_one, hi]

/-- Subtracting one from `0` gives the last index. -/
theorem zero_sub_one_eq_last {n : ℕ} : (0 : Fin (n + 1)) - 1 = last n :=
  (eq_sub_of_add_eq (last_add_one n)).symm

/-- Subtracting one from a successor gives the corresponding `Fin.castSucc`. -/
@[simp]
theorem succ_sub_one_eq_castSucc {n : ℕ} (i : Fin n) : i.succ - 1 = castSucc i :=
  (eq_sub_of_add_eq coeSucc_eq_succ).symm

/-- The last index of `Fin (n + 1)` is not `0` when `n ≠ 0`. -/
theorem last_ne_zero {n : ℕ} (hn : n ≠ 0) : last n ≠ (0 : Fin (n + 1)) :=
  mt last_eq_zero_iff.1 hn

/-- The penultimate index of `Fin (n + 2)` is not `0` when `n ≠ 0`. -/
theorem castSucc_last_ne_zero {n : ℕ} (hn : n ≠ 0) : castSucc (last n) ≠ (0 : Fin (n + 2)) :=
  castSucc_ne_zero_iff.2 (last_ne_zero hn)

/-- The penultimate index of `Fin (n + 2)` is not `1` when `n ≠ 1`. -/
theorem castSucc_last_ne_one {n : ℕ} (hn : n ≠ 1) : castSucc (last n) ≠ (1 : Fin (n + 2)) :=
  ne_of_val_ne (by simp only [val_castSucc, val_last, val_one]; omega)

/-- The last index of `Fin (n + 2)` is not `1` when `n ≠ 0`. -/
theorem last_ne_one {n : ℕ} (hn : n ≠ 0) : last (n + 1) ≠ (1 : Fin (n + 2)) :=
  ne_of_val_ne (by simp only [val_last, val_one]; omega)

/-- An index of `Fin (n + 2)` that is at least `n` is the penultimate or the last one. -/
theorem eq_castSucc_last_or_eq_last {n : ℕ} {i : Fin (n + 2)} (hi : n ≤ i.val) :
    i = castSucc (last n) ∨ i = last (n + 1) := by
  have := i.isLt
  simp only [Fin.ext_iff, val_castSucc, val_last]
  omega

/-- The indices of `Fin (n + 2)` greater than `1` are the double successors of indices of
`Fin n`. -/
theorem exists_succ_succ_eq {n : ℕ} {j : Fin (n + 2)} :
    (∃ k : Fin n, k.succ.succ = j) ↔ 1 < j := by
  refine ⟨by rintro ⟨k, rfl⟩; simp [lt_def], fun hj => ?_⟩
  cases j using cases with
  | zero => exact absurd hj (by simp)
  | succ j =>
    cases j using cases with
    | zero => exact absurd hj (by simp)
    | succ k => exact ⟨k, rfl⟩

/-- A sum over `Fin (n + 1)` with the first and the last summands split off. -/
theorem sum_univ_eq_zero_add_last_add_sum_erase {n : ℕ} {M : Type*} [AddCommMonoid M]
    (hn : n ≠ 0)
    (f : Fin (n + 1) → M) :
    ∑ i, f i = f 0 + f (last n) + ∑ i ∈ (Finset.univ.erase 0).erase (last n), f i := by
  rw [add_assoc, Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨mt last_eq_zero_iff.1 hn, Finset.mem_univ _⟩),
    Finset.add_sum_erase _ _ (Finset.mem_univ 0)]

open Fin.NatCast in
/-- The cast of a natural number `0 < a < n` to `Fin n` is nonzero. -/
theorem natCast_ne_zero {n a : ℕ} [NeZero n] (ha : a ≠ 0) (han : a < n) : (a : Fin n) ≠ 0 :=
  natCast_eq_zero.not.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha) han)

/-- The element `1` of `Fin m` has value `1` once `2 ≤ m`. Unlike `Fin.val_one`, this applies
when `m` is not syntactically of the form `n + 2`. -/
theorem val_one_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) : ((1 : Fin m) : ℕ) = 1 := by
  rw [val_one', Nat.mod_eq_of_lt hm]

/-- The even index `2 * k` of a pair `(2 * k, 2 * k + 1)` indexed by `k : Fin ℓ` lies in
`Fin (2 * ℓ + 1)`. -/
theorem two_mul_val_lt_two_mul_add_one {ℓ : ℕ} (k : Fin ℓ) : 2 * (k : ℕ) < 2 * ℓ + 1 := by
  omega

/-- The odd index `2 * k + 1` of a pair `(2 * k, 2 * k + 1)` indexed by `k : Fin ℓ` lies in
`Fin (2 * ℓ + 1)`. -/
theorem two_mul_val_add_one_lt_two_mul_add_one {ℓ : ℕ} (k : Fin ℓ) :
    2 * (k : ℕ) + 1 < 2 * ℓ + 1 := by
  omega

/-- Below the top element of `Fin n`, the order successor increments the value. -/
theorem val_orderSucc_of_lt {n : ℕ} {i : Fin n} (h : (i : ℕ) + 1 < n) :
    ((Order.succ i : Fin n) : ℕ) = (i : ℕ) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = j.castSucc := ⟨⟨(i : ℕ), by omega⟩, by ext; simp⟩
  simp

/-- At the top element of `Fin n` the order successor is that element itself. -/
theorem orderSucc_eq_self_of_not_lt {n : ℕ} {i : Fin n} (h : ¬(i : ℕ) + 1 < n) :
    (Order.succ i : Fin n) = i :=
  IsMax.succ_eq fun b _ => le_def.2 (by have := b.isLt; have := i.isLt; omega)

/-- Two insertions into a tuple commute, up to reindexing: inserting `a` at `i` after inserting
`b` at `j` is inserting `b` at `i.succAbove j` after inserting `a` at `j.predAbove i`.  This is the
dual of `Fin.removeNth_removeNth_eq_swap`. -/
theorem insertNth_insertNth {n : ℕ} {β : Sort*} (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : β)
    (x : Fin n → β) :
    @insertNth _ (fun _ ↦ β) i a (@insertNth _ (fun _ ↦ β) j b x) =
      @insertNth _ (fun _ ↦ β) (i.succAbove j) b
        (@insertNth _ (fun _ ↦ β) (j.predAbove i) a x) := by
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  rcases eq_self_or_eq_succAbove (j.predAbove i) k with rfl | ⟨k, rfl⟩
  · simp only [removeNth, succAbove_succAbove_predAbove, insertNth_apply_same]
  · simp only [removeNth, succAbove_succAbove_succAbove_predAbove, insertNth_apply_succAbove]

/-- Inserting in the first block of an appended tuple is insertion in its first factor. -/
theorem insertNth_append_castAdd {n m : ℕ} {β : Sort*} (i : Fin (n + 1)) (a : β)
    (x : Fin n → β) (y : Fin m → β) :
    (Fin.cast (by omega : (n + 1) + m = (n + m) + 1) (i.castAdd m)).insertNth a
        (append x y) =
      append (i.insertNth a x) y ∘ Fin.cast (by omega) := by
  symm
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  induction k using addCases with
  | left k =>
      have hk : Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
          ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.castAdd m)) =
          (i.succAbove k).castAdd m := by
        apply Fin.ext
        simp only [val_cast, val_succAbove, val_castAdd]
      simp [removeNth, Function.comp_apply, hk]
  | right k =>
      have hk : Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
          ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.natAdd n)) =
          k.natAdd (n + 1) := by
        apply Fin.ext
        simp only [val_cast, val_succAbove, val_castAdd, val_natAdd]
        have := i.isLt
        split_ifs <;> omega
      simp [removeNth, Function.comp_apply, hk]

/-- Inserting in the second block of an appended tuple is insertion in its second factor. -/
theorem insertNth_append_natAdd {n m : ℕ} {β : Sort*} (i : Fin (m + 1)) (a : β)
    (x : Fin n → β) (y : Fin m → β) :
    (i.natAdd n).insertNth a (append x y) = append x (i.insertNth a y) := by
  symm
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  induction k using addCases with
  | left k => simp [removeNth, natAdd_succAbove_castAdd]
  | right k => simp [removeNth, natAdd_succAbove_natAdd]

/-! ### Inserting an entry into a tuple indexed by a sum of two blocks -/

/-- Inserting `x` at a slot `i` of the first block of `Fin ((k + 1) + (l + 1))` and restricting to
that block is inserting `x` at `i` into the restriction of `y` to its first `k` entries. -/
theorem insertNth_castAdd_comp_castAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) :
    (fun a : Fin (k + 1) => insertNth (α := fun _ => α)
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y (castAdd (l + 1) a)) =
      insertNth (α := fun _ => α) i x
        (fun b : Fin k => y (Fin.cast (show k + (l + 1) = k + 1 + l by omega)
          (castAdd (l + 1) b))) := by
  rw [eq_insertNth_iff]
  refine ⟨insertNth_apply_same _ _ _, funext fun b => ?_⟩
  have : (castAdd (l + 1) (i.succAbove b) : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (castAdd (l + 1) b)) := by
    ext
    simp only [val_castAdd, val_succAbove, val_cast]
  simp only [removeNth, this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the first block of `Fin ((k + 1) + (l + 1))` leaves the entries of
the second block as the corresponding entries of `y`, shifted down by one. -/
@[simp]
theorem insertNth_castAdd_apply_natAdd {α : Type*} {k l : ℕ} (i : Fin (k + 1)) (x : α)
    (y : Fin (k + 1 + l) → α) (b : Fin (l + 1)) :
    insertNth (α := fun _ => α) (castAdd (l + 1) i : Fin (k + 1 + l + 1)) x y
      (natAdd (k + 1) b) =
      y (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
  have : (natAdd (k + 1) b : Fin (k + 1 + l + 1)) =
      (castAdd (l + 1) i : Fin (k + 1 + l + 1)).succAbove
        (Fin.cast (show k + (l + 1) = k + 1 + l by omega) (natAdd k b)) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove, val_cast]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot of the second block of `Fin (k + (l + 1))` leaves the entries of the
first block as the corresponding entries of `y`. -/
@[simp]
theorem insertNth_natAdd_apply_castAdd {α : Type*} {k l : ℕ} (i : Fin (l + 1)) (x : α)
    (y : Fin (k + l) → α) (a : Fin k) :
    insertNth (α := fun _ => α) (natAdd k i : Fin (k + l + 1)) x y
      (castAdd (l + 1) a) = y (castAdd l a) := by
  have : (castAdd (l + 1) a : Fin (k + l + 1)) =
      (natAdd k i : Fin (k + l + 1)).succAbove (castAdd l a) := by
    ext
    simp only [val_natAdd, val_castAdd, val_succAbove]
    split_ifs <;> omega
  rw [this, insertNth_apply_succAbove]

/-- Inserting `x` at a slot `i` of the second block of `Fin (k + (l + 1))` and restricting to that
block is inserting `x` at `i` into the restriction of `y` to its last `l` entries. -/
theorem insertNth_natAdd_comp_natAdd {α : Type*} {k l : ℕ} (i : Fin (l + 1)) (x : α)
    (y : Fin (k + l) → α) :
    (fun b : Fin (l + 1) => insertNth (α := fun _ => α)
      (natAdd k i : Fin (k + l + 1)) x y (natAdd k b)) =
      insertNth (α := fun _ => α) i x (fun c : Fin l => y (natAdd k c)) := by
  rw [eq_insertNth_iff]
  refine ⟨insertNth_apply_same _ _ _, funext fun c => ?_⟩
  have : (natAdd k (i.succAbove c) : Fin (k + l + 1)) =
      (natAdd k i : Fin (k + l + 1)).succAbove (natAdd k c) := by
    ext
    simp only [val_natAdd, val_succAbove]
    split_ifs <;> omega
  simp only [removeNth, this, insertNth_apply_succAbove]

/-- An open interval in `Fin n` with `n ≤ 2` is empty. -/
theorem Ioo_eq_empty_of_le_two {n : ℕ} (hn : n ≤ 2) (a b : Fin n) : Finset.Ioo a b = ∅ :=
  Finset.card_eq_zero.1 (by rw [card_Ioo]; omega)

/-- A finset inside an open interval in `Fin n` with `n ≤ 2` is empty. -/
theorem eq_empty_of_subset_Ioo_of_le_two {n : ℕ} (hn : n ≤ 2) {a b : Fin n}
    {s : Finset (Fin n)} (hs : s ⊆ Finset.Ioo a b) : s = ∅ :=
  Finset.subset_empty.1 (hs.trans (Ioo_eq_empty_of_le_two hn a b).subset)

/-- Each face map `l.succAbove : Fin (m + 1) → Fin (m + 2)` has a monotone retraction: there is an
order homomorphism `ρ` with `l.succAbove (ρ v) = v` for every `v ≠ l`. -/
theorem exists_orderHom_succAbove_eq {m : ℕ} (l : Fin (m + 2)) :
    ∃ ρ : Fin (m + 2) →o Fin (m + 1), ∀ v, v ≠ l → l.succAbove (ρ v) = v := by
  by_cases hl : l = last (m + 1)
  · subst hl
    refine ⟨(last m).predAboveOrderHom, fun v hv ↦ ?_⟩
    rw [← succ_last] at hv ⊢
    exact succ_succAbove_predAbove hv
  · refine ⟨(l.castPred hl).predAboveOrderHom, fun v hv ↦ ?_⟩
    have := succAbove_predAbove (p := l.castPred hl) (i := v)
      (by rwa [castSucc_castPred])
    rwa [castSucc_castPred] at this

end Fin

namespace TauCeti

/-- After swapping coordinates zero and `d`, the entries of `Fin.cons a y` at indices at least
`d` vanish exactly when `a` and the entries of `y` at indices at least `d` vanish. -/
theorem forall_cons_swap_eq_zero_iff {α : Type*} [Zero α] {n d : ℕ}
    (hd : d ≤ n) (a : α) (y : Fin n → α) :
    (∀ i : Fin (n + 1), d ≤ i.val →
      (Fin.cons a y : Fin (n + 1) → α) (Equiv.swap 0 ⟨d, by omega⟩ i) = 0) ↔
      a = 0 ∧ ∀ j : Fin n, d ≤ j.val → y j = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa using h ⟨d, by omega⟩ (by simp)
    · have h0 : j.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero j
      have hd' : j.succ ≠ (⟨d, by omega⟩ : Fin (n + 1)) := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_succ] at this
        omega
      simpa [Equiv.swap_apply_of_ne_of_ne h0 hd'] using h j.succ (by simp; omega)
  · rintro ⟨ha, hy⟩ i hi
    by_cases hid : i = ⟨d, by omega⟩
    · rw [hid, Equiv.swap_apply_right, Fin.cons_zero]
      exact ha
    have hi0 : i ≠ 0 := by
      intro h0
      subst i
      have : d = 0 := by simpa using hi
      apply hid
      ext
      simp [this]
    rw [Equiv.swap_apply_of_ne_of_ne hi0 hid]
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) hi0
    have hne : j.val + 1 ≠ d := fun h ↦ hid (Fin.ext h)
    exact hy j (by simp only [Fin.val_succ] at hi; omega)

/-- A decreasing parent table gives a word carrying its root to every vertex. -/
theorem exists_foldl_eq_of_parent {n : ℕ} {J : Type*}
    (step : Fin (n + 1) → J → Fin (n + 1))
    (parent : Fin n → Fin (n + 1)) (edge : Fin n → J)
    (hparent : ∀ a, (parent a : ℕ) < (a.succ : ℕ))
    (hstep : ∀ a, step (parent a) (edge a) = a.succ) (a : Fin (n + 1)) :
    ∃ l : List J, l.foldl step 0 = a := by
  have aux : ∀ m, ∀ hm : m < n + 1,
      ∃ l : List J, l.foldl step 0 = (⟨m, hm⟩ : Fin (n + 1)) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        by_cases hzero : m = 0
        · subst m
          exact ⟨[], rfl⟩
        · let c : Fin n := ⟨m - 1, by omega⟩
          have hsucc : c.succ = (⟨m, hm⟩ : Fin (n + 1)) := by
            apply Fin.ext
            simp [c]
            omega
          obtain ⟨l, hl⟩ := ih (parent c)
            (by
              have hlt := hparent c
              have hval : (c.succ : ℕ) = m := congrArg Fin.val hsucc
              rwa [hval] at hlt)
            (parent c).isLt
          refine ⟨l ++ [edge c], ?_⟩
          rw [List.foldl_append, hl]
          simpa only [List.foldl_cons, List.foldl_nil, hstep] using hsucc
  exact aux a a.isLt

open Set

/-- No value of a monotone `Fin` family lies strictly between consecutive entries. -/
theorem notMem_Ioo_castSucc_succ {β : Type*} [Preorder β] {n : ℕ} (a : Fin (n + 1) → β)
    (ha : Monotone a) (i : Fin n) (k : Fin (n + 1)) :
    a k ∉ Set.Ioo (a i.castSucc) (a i.succ) := by
  intro hk
  by_cases hki : k ≤ i.castSucc
  · exact (not_lt_of_ge (ha hki)) hk.1
  · have hik : i.succ ≤ k := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at hki ⊢
      omega
    exact (not_lt_of_ge (ha hik)) hk.2

/-- A point between the first and last values of a `Fin` family with at least two entries lies
between consecutive values. The family need not be monotone. -/
theorem exists_mem_Icc_castSucc_succ {β : Type*} [LinearOrder β] {n : ℕ}
    (a : Fin (n + 1) → β) (hn : n ≠ 0)
    {x : β} (hx : x ∈ Set.Icc (a 0) (a (Fin.last n))) :
    ∃ i : Fin n, x ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : ∃ i : Fin (n + 1), x ≤ a i.succ := ⟨Fin.last n, hx.2⟩
  -- Formal source: Mathlib's Fin.find least-index API.
  refine ⟨Fin.find _ h, ?_, Fin.find_spec h⟩
  cases hi : Fin.find _ h using Fin.cases with
  | zero => exact hx.1
  | succ i =>
    exact (not_le.mp (Fin.find_min h (j := i.castSucc)
      (by rw [hi]; exact i.castSucc_lt_succ))).le

/-- In a linear order, the two outer rays of a `Fin (n + 1)` family and the consecutive closed
intervals between its values cover the whole order. The family need not be monotone. -/
theorem univ_eq_Iic_union_Ici_union_iUnion_Icc_castSucc_succ {β : Type*} [LinearOrder β] {n : ℕ}
    (b : Fin (n + 1) → β) :
    (univ : Set β) =
      (Iic (b 0) ∪ Ici (b (Fin.last n))) ∪ ⋃ j : Fin n, Icc (b j.castSucc) (b j.succ) := by
  ext x
  simp only [mem_univ, mem_union, mem_iUnion, mem_Iic, mem_Ici, true_iff]
  by_cases hl : x ≤ b 0
  · exact Or.inl (Or.inl hl)
  by_cases hr : b (Fin.last n) ≤ x
  · exact Or.inl (Or.inr hr)
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [Fin.last_zero] at hr
    exact hr (le_of_not_ge hl)
  exact Or.inr (exists_mem_Icc_castSucc_succ b hn
    ⟨(le_of_not_ge hl), (le_of_not_ge hr)⟩)

/-- Points of a family lying in the range of a monotone `Fin (n + 1)` family are at least its
first value. -/
theorem apply_zero_le_of_forall_mem_range {β : Type*} [Preorder β] {n : ℕ} {b : Fin (n + 1) → β}
    (hb : Monotone b) {ι : Type*} {p : ι → Prop} {a : ι → β} (h : ∀ i, p i → a i ∈ range b) :
    ∀ i, p i → b 0 ≤ a i := by
  intro i hi
  obtain ⟨j, hj⟩ := h i hi
  rw [← hj]
  exact hb j.zero_le

/-- Points of a family lying in the range of a monotone `Fin (n + 1)` family are at most its last
value. -/
theorem le_apply_last_of_forall_mem_range {β : Type*} [Preorder β] {n : ℕ} {b : Fin (n + 1) → β}
    (hb : Monotone b) {ι : Type*} {p : ι → Prop} {a : ι → β} (h : ∀ i, p i → a i ∈ range b) :
    ∀ i, p i → a i ≤ b (Fin.last n) := by
  intro i hi
  obtain ⟨j, hj⟩ := h i hi
  rw [← hj]
  exact hb j.le_last

end TauCeti

namespace Fin

/-- A function on `Fin (k + 1)` that avoids the value `c`, starts above it and ends below it, drops
below `c` at some step: there is `i` with `g i.succ < c < g i.castSucc`. -/
theorem exists_succ_lt_lt_castSucc {α : Type*} [LinearOrder α] {k : ℕ} {g : Fin (k + 1) → α}
    {c : α} (hne : ∀ i, g i ≠ c)
    (h0 : c < g 0) (hl : g (last k) < c) :
    ∃ i : Fin k, g i.succ < c ∧ c < g i.castSucc := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact (h0.trans' hl).false
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Icc_castSucc_succ (β := αᵒᵈ)
    (fun j ↦ OrderDual.toDual (g j)) hk (x := OrderDual.toDual c) ⟨h0.le, hl.le⟩
  exact ⟨i, lt_of_le_of_ne hi.2 (hne _), lt_of_le_of_ne hi.1 (hne _).symm⟩

/-! ### Gluing two chains at a common point

A chain `x₁ : Fin (k₁ + 1) → α` ending where a chain `x₂ : Fin (k₂ + 1) → α` starts glues to the
chain `Fin.append (Fin.init x₁) x₂ : Fin (k₁ + k₂ + 1) → α`, which runs through `x₁` and then
through `x₂`. -/

section AppendInit

variable {α β : Type*} {k₁ k₂ : ℕ} {x₁ : Fin (k₁ + 1) → α} {x₂ : Fin (k₂ + 1) → α}

/-- Two chains glued at a common point run through the first one on its indices. -/
theorem append_init_castLE (h : x₁ (last k₁) = x₂ 0) (l : Fin (k₁ + 1)) :
    append (init x₁) x₂ (castLE (by omega) l : Fin (k₁ + k₂ + 1)) = x₁ l := by
  rcases eq_castSucc_or_eq_last l with ⟨l, rfl⟩ | rfl
  · rw [castLE_castSucc, append_left', init]
  · rw [show (castLE (by omega) (last k₁) : Fin (k₁ + (k₂ + 1))) = natAdd k₁ 0 from
      Fin.ext (by simp), append_right, h]

/-- Two chains glued at a common point start where the first one starts. -/
theorem append_init_zero (h : x₁ (last k₁) = x₂ 0) :
    append (init x₁) x₂ (0 : Fin (k₁ + k₂ + 1)) = x₁ 0 := by
  rw [← castLE_zero (show k₁ + 1 ≤ k₁ + k₂ + 1 by omega), append_init_castLE h]

/-- Two chains glued at a common point end where the second one ends. -/
theorem append_init_last : append (init x₁) x₂ (last (k₁ + k₂)) = x₂ (last k₂) := by
  rw [← natAdd_last, append_right]

/-- Every point of two chains glued together is a point of one of them. -/
theorem append_init_eq_or_eq (l : Fin (k₁ + k₂ + 1)) :
    (∃ l₁, append (init x₁) x₂ l = x₁ l₁) ∨ ∃ l₂, append (init x₁) x₂ l = x₂ l₂ :=
  addCases (motive := fun l : Fin (k₁ + (k₂ + 1)) ↦
    (∃ l₁, append (init x₁) x₂ l = x₁ l₁) ∨ ∃ l₂, append (init x₁) x₂ l = x₂ l₂)
    (fun l ↦ .inl ⟨l.castSucc, append_left _ _ l⟩) (fun l ↦ .inr ⟨l, append_right _ _ l⟩) l

/-- **The steps of two chains glued together are the steps of the two chains.** If every step
`(x₁ j.castSucc, x₁ j.succ)` of the first chain, labelled by `z₁ j`, and every step of the second
chain, labelled by `z₂ j`, satisfies `P`, then so does every step of the glued chain, labelled by
`Fin.append z₁ z₂`. -/
theorem forall_append_init_castSucc_succ {z₁ : Fin k₁ → β} {z₂ : Fin k₂ → β}
    (h : x₁ (last k₁) = x₂ 0) {P : α → α → β → Prop}
    (h₁ : ∀ j, P (x₁ j.castSucc) (x₁ j.succ) (z₁ j))
    (h₂ : ∀ j, P (x₂ j.castSucc) (x₂ j.succ) (z₂ j)) (j : Fin (k₁ + k₂)) :
    P (append (init x₁) x₂ j.castSucc) (append (init x₁) x₂ j.succ) (append z₁ z₂ j) := by
  refine addCases (motive := fun j : Fin (k₁ + k₂) ↦
    P (append (init x₁) x₂ j.castSucc) (append (init x₁) x₂ j.succ) (append z₁ z₂ j))
    (fun j ↦ ?_) (fun j ↦ ?_) j
  · rw [castSucc_castAdd, append_left, append_left, init,
      show (castAdd k₂ j).succ = (castLE (by omega) j.succ : Fin (k₁ + k₂ + 1)) from
        Fin.ext (by simp), append_init_castLE h]
    exact h₁ j
  · rw [← natAdd_castSucc, succ_natAdd, append_right, append_right, append_right]
    exact h₂ j

end AppendInit

end Fin

/-- **The steps of an antitone sequence overlap only at their ends.** If `a : Fin (n + 1) → α` is
antitone, a point strictly between `a (i + 1)` and `a i` lies between `a (j + 1)` and `a j` only
for `j = i`. -/
theorem Antitone.eq_of_mem_Ioo_of_mem_Icc_fin {α : Type*} [Preorder α] {n : ℕ}
    {a : Fin (n + 1) → α} (ha : Antitone a) {i j : Fin n} {x : α}
    (hi : x ∈ Set.Ioo (a i.succ) (a i.castSucc)) (hj : x ∈ Set.Icc (a j.succ) (a j.castSucc)) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd (hj.2.trans (ha (Fin.succ_le_castSucc_iff.2 hij))) (not_le_of_gt hi.1)
  · rfl
  · exact absurd ((ha (Fin.succ_le_castSucc_iff.2 hij)).trans hj.1) (not_le_of_gt hi.2)

namespace TauCeti

/-- **Adding one in `Fin n` never returns to the same element** when `2 ≤ n`. -/
theorem add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have hone : (1 : Fin n) = 0 := by
    apply add_left_cancel (a := i)
    simpa using h
  have hval := congrArg Fin.val hone
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval

/-- **Adding one twice in `Fin n` never returns to the same element** when `3 ≤ n`. -/
theorem add_one_add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 + 1 ≠ i := by
  intro h
  have htwo : (1 + 1 : Fin n) = 0 := by
    apply add_left_cancel (a := i)
    simpa [add_assoc] using h
  have hval := congrArg Fin.val htwo
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval

/-- Subtracting one in `Fin n` never returns to the same element when `2 ≤ n`. -/
theorem sub_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i := fun h ↦
  add_one_ne_self hn (i - 1) (by rw [sub_add_cancel, h])

/-- In `Fin n` with `3 ≤ n`, the successor and the predecessor of an element are distinct. -/
theorem add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i - 1 :=
  mt eq_sub_iff_add_eq.1 (add_one_add_one_ne_self hn i)

/-- **A function on `Fin (n + 1)` unchanged by adding one is constant.** -/
theorem apply_eq_apply_zero_of_add_one {β : Type*} {n : ℕ} {f : Fin (n + 1) → β}
    (h : ∀ i, f (i + 1) = f i) (i : Fin (n + 1)) : f i = f 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← Fin.coeSucc_eq_succ, h, ih]

/-- **Adding one in `Fin n` flips the sign `(-1) ^ ·` read off the value** when `n` is even.  The
wraparound at the last index respects the sign exactly because `n` is even. -/
theorem neg_one_pow_val_add_one {M : Type*} [Monoid M] [HasDistribNeg M] {n : ℕ} [NeZero n]
    (hn : Even n) (i : Fin n) : (-1 : M) ^ ((i + 1 : Fin n) : ℕ) = -(-1 : M) ^ (i : ℕ) := by
  have hval : ((i + 1 : Fin n) : ℕ) = (i.val + 1) % n := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [hval]
  rcases Nat.lt_or_ge (i.val + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, pow_succ, mul_neg_one]
  · have hi : i.val + 1 = n := by have := i.isLt; omega
    have hn' : Even (i.val + 1) := by rw [hi]; exact hn
    have hodd : Odd i.val := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hn')
    rw [hi, Nat.mod_self, pow_zero, hodd.neg_one_pow, neg_neg]

end TauCeti

namespace Equiv.Perm

/-- A permutation of `Fin 2` is either the identity or the transposition. -/
theorem eq_one_or_swap_fin_two (e : Equiv.Perm (Fin 2)) :
    e = 1 ∨ e = Equiv.swap 0 1 := by
  by_cases h0 : e 0 = 0
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · apply Fin.eq_one_of_ne_zero
      intro h1
      exact Fin.zero_ne_one (e.injective (h1.trans h0.symm)).symm
  · right
    have h0' : e 0 = 1 := Fin.eq_one_of_ne_zero _ h0
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h0'
    · have h1 : e 1 = 0 := by
        by_contra h
        have h1' : e 1 = 1 := Fin.eq_one_of_ne_zero _ h
        exact Fin.zero_ne_one (e.injective (h1'.trans h0'.symm)).symm
      simpa using h1

/-- The permutations of `Fin 2`, as a finite set, are the identity and the transposition. -/
theorem univ_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} := by
  classical
  ext e
  simpa using e.eq_one_or_swap_fin_two

/-- A function of a pair that is unchanged by swapping the two entries is unchanged by every
permutation of the entries. -/
theorem apply_comp_fin_two {α β : Type*} (σ : Equiv.Perm (Fin 2)) {f : (Fin 2 → α) → β}
    (hf : ∀ a b, f ![a, b] = f ![b, a]) (μ : Fin 2 → α) : f (μ ∘ σ) = f μ := by
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl
  · rfl
  · have hswap : μ ∘ Equiv.swap 0 1 = ![μ 1, μ 0] := by
      ext i
      fin_cases i <;> simp
    have hμ : μ = ![μ 0, μ 1] := by
      ext i
      fin_cases i <;> simp
    rw [hswap, ← hf, ← hμ]

end Equiv.Perm

namespace TauCeti

/-- **A shifted indicator picks out one summand.** Summing `f` over `Fin n` against the indicator
of `b = k + j` gives `f` at the index `b - j` when that is a valid index and `j ≤ b`, and `0`
otherwise. -/
theorem sum_ite_val_add {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (b j : ℕ) :
    ∑ k : Fin n, (if b = (k : ℕ) + j then f k else 0)
      = if h : b - j < n ∧ j ≤ b then f ⟨b - j, h.1⟩ else 0 := by
  by_cases h : b - j < n ∧ j ≤ b
  · have hb : ∀ k : Fin n, (b = (k : ℕ) + j) = (k = (⟨b - j, h.1⟩ : Fin n)) := by
      intro k
      have := h.2
      simp only [Fin.ext_iff, eq_iff_iff]
      omega
    simp only [hb, dite_eq_left h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro k _
    have := k.isLt
    exact ite_eq_right (by omega)

/-- **An indicator of an index value picks out one summand.** Summing `f` over `Fin n` against the
indicator of `b = k` gives `f` at the index `b` when that is a valid index, and `0` otherwise: the
case `j = 0` of `TauCeti.sum_ite_val_add`. -/
theorem sum_ite_eq_val {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (b : ℕ) :
    ∑ k : Fin n, (if b = (k : ℕ) then f k else 0) = if h : b < n then f ⟨b, h⟩ else 0 := by
  simpa using sum_ite_val_add f b 0

/-- `TauCeti.sum_ite_eq_val` with the indicator of `k = b`. -/
theorem sum_ite_val_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) (b : ℕ) :
    ∑ k : Fin n, (if (k : ℕ) = b then f k else 0) = if h : b < n then f ⟨b, h⟩ else 0 := by
  simpa [eq_comm] using sum_ite_eq_val f b

open _root_.Finset in
/-- Listing blocks of sizes `d 0, …, d (k - 1)` consecutively, `finSigmaFinEquiv` orders the
entries lexicographically: first by block, then by position within the block. -/
theorem finSigmaFinEquiv_lt_finSigmaFinEquiv_iff {k : ℕ} {d : Fin k → ℕ}
    {x y : (i : Fin k) × Fin (d i)} :
    finSigmaFinEquiv x < finSigmaFinEquiv y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2 : ℕ) < y.2 := by
  -- The offset of block `i` is the sum of the sizes of the blocks before it.
  set s : Fin k → ℕ := fun i ↦ ∑ j : Fin i, d (Fin.castLE i.isLt.le j) with hs
  have hoff (i j : Fin k) (h : i < j) : s i + d i ≤ s j := by
    set F : ℕ → ℕ := fun l ↦ if h : l < k then d ⟨l, h⟩ else 0
    have hF (i : Fin k) : s i = ∑ l ∈ range i, F l := by
      rw [hs, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_congr _ _ fun l ↦ ?_
      simp [F, l.isLt.trans i.isLt, Fin.castLE]
    have hFi : F i = d i := by simp [F]
    rw [hF, hF, ← hFi, ← sum_range_succ, ← sum_range_add_sum_Ico F (Fin.lt_def.1 h)]
    exact Nat.le_add_right _ _
  have hval (x : (i : Fin k) × Fin (d i)) : (finSigmaFinEquiv x : ℕ) = s x.1 + x.2 :=
    finSigmaFinEquiv_apply x
  rw [Fin.lt_def, hval, hval]
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, c⟩
  dsimp only
  rcases lt_trichotomy i j with h | rfl | h
  · have := hoff i j h
    simp only [h, true_or, iff_true]
    omega
  · simp
  · have := hoff j i h
    simp only [h.not_gt, h.ne', false_and, or_self, iff_false, not_lt]
    omega

/-! ### Cyclic index arithmetic in `Fin 3` -/

/-- **A distinct index of `Fin 3` is one of the two shifts of the other.** -/
theorem eq_add_one_or_eq_add_two_fin_three {i j : Fin 3} (h : i ≠ j) : i = j + 1 ∨ i = j + 2 := by
  revert h; revert i j; decide

/-- **Two functions on `Fin 3` agreeing at an index and at its two shifts are equal.** -/
theorem funext_fin_three {α : Sort*} {f g : Fin 3 → α} (i : Fin 3) (h₀ : f i = g i)
    (h₁ : f (i + 1) = g (i + 1)) (h₂ : f (i + 2) = g (i + 2)) : f = g := by
  funext j
  obtain rfl | hj := eq_or_ne j i
  · exact h₀
  obtain rfl | rfl := eq_add_one_or_eq_add_two_fin_three hj
  exacts [h₁, h₂]

/-- **Shifting an index of `Fin 3` by one twice is shifting it by two.** -/
theorem add_one_add_one_fin_three (j : Fin 3) : j + 1 + 1 = j + 2 := by revert j; decide

/-- **Shifting an index of `Fin 3` by one and then by two returns to it.** -/
theorem add_one_add_two_fin_three (j : Fin 3) : j + 1 + 2 = j := by revert j; decide

/-- **Shifting an index of `Fin 3` by two and then by one returns to it.** -/
theorem add_two_add_one_fin_three (j : Fin 3) : j + 2 + 1 = j := by revert j; decide

/-- **Shifting an index of `Fin 3` by two twice is shifting it by one.** -/
theorem add_two_add_two_fin_three (j : Fin 3) : j + 2 + 2 = j + 1 := by revert j; decide

/-- **A sum over `Fin 3` read off starting from an arbitrary index.** -/
theorem sum_fin_three_rotate {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (j : Fin 3) :
    ∑ m, f m = f j + f (j + 1) + f (j + 2) := by
  have h : ∑ m : Fin 3, f (j + m) = ∑ m : Fin 3, f m :=
    Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ => rfl
  rw [← h, Fin.sum_univ_three, add_zero]

/-- Evaluating a dependent family `x : ∀ i, Fin (f i) → α` at equal outer indices `a = b` and
finite ordinals with equal underlying values produces the same value. -/
theorem apply_fin_eq_of_val_eq {ι : Sort*} {f : ι → ℕ} {α : Sort*}
    (x : ∀ i, Fin (f i) → α) {a b : ι} (hab : a = b)
    {j₁ : Fin (f a)} {j₂ : Fin (f b)} (hj : j₁.val = j₂.val) :
    x a j₁ = x b j₂ := by
  subst hab
  exact congrArg (x a) (Fin.ext hj)

/-- The two-block ranking of `Fin m` placing indices `< r` in block `0` and indices `≥ r` in
block `1`. -/
def twoBlockPartition (m r : ℕ) (i : Fin m) : Fin 2 :=
  if i.val < r then 0 else 1

/-- Evaluation of `twoBlockPartition m r` at `i : Fin m`. -/
theorem twoBlockPartition_apply (m r : ℕ) (i : Fin m) :
    twoBlockPartition m r i = if i.val < r then 0 else 1 := by
  rfl

/-- The first block of `twoBlockPartition m r` has cardinality `r` whenever `r ≤ m`. -/
theorem card_twoBlockPartition_zero {m r : ℕ} (hrm : r ≤ m) :
    Fintype.card {i : Fin m // twoBlockPartition m r i = 0} = r := by
  simp [twoBlockPartition_apply, Fintype.card_subtype, Fin.card_filter_val_lt, hrm]

/-- The second block of `twoBlockPartition m r` has cardinality `m - r` whenever `r ≤ m`. -/
theorem card_twoBlockPartition_one {m r : ℕ} (hrm : r ≤ m) :
    Fintype.card {i : Fin m // twoBlockPartition m r i = 1} = m - r := by
  have hpred : ∀ i : Fin m, (twoBlockPartition m r i = 1) ↔ ¬ twoBlockPartition m r i = 0 :=
    fun i ↦ by simp only [twoBlockPartition_apply]; split_ifs <;> simp
  simp [hpred, Fintype.card_subtype_compl, card_twoBlockPartition_zero hrm]

end TauCeti

/-- Consecutive elements `a, b : Fin n` with `(a : ℕ) + 1 = b` form a cover pair `a ⋖ b`. -/
theorem Fin.covBy_of_val_add_one_eq {n : ℕ} {a b : Fin n} (h : (a : ℕ) + 1 = b) : a ⋖ b :=
  Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr h)

/-- `i.castSucc` is covered by `i.succ` in `Fin (n + 1)`. -/
theorem Fin.castSucc_covBy_succ {n : ℕ} (i : Fin n) : i.castSucc ⋖ i.succ :=
  Fin.covBy_of_val_add_one_eq rfl
