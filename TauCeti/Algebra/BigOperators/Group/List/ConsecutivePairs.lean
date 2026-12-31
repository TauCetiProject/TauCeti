/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.List.Zip
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import TauCeti.Data.List.Zip

/-!
# Products and sums over the consecutive pairs of a list

The partial products of a word `w` in a group, started at `x`, are the entries of the list
`w.scanl (· * ·) x`, and the steps of this path are its consecutive pairs. In a finite group, the
number of steps from `z` to `z * s`, summed over all starting points `x`, does not depend on `z`: it
is the number of occurrences of `s` in `w`.

The consecutive pairs of an increasing list, possibly with repetitions, are the intervals into
which the list cuts the range between its first and its last entry. A nondegenerate interval that
the list does not cut is in exactly one of them.

## Main results

* `List.sum_count_consecutivePairs_scanl_mul`, `List.sum_count_consecutivePairs_scanl_add`: over all
  starting points in a finite group, the paths of partial products (sums) of a word `w` step from
  `z` to `z * s` (`z + s`) as many times as `s` occurs in `w`.
* `List.IsChain.prod_consecutivePairs_ite`, `List.IsChain.sum_consecutivePairs_ite`: the product
  (sum) over the consecutive pairs of an increasing list of a value that is `1` (`0`) unless the
  pair contains a given interval.
-/

public section

namespace List

/-- For a word `w` in a finite group, the paths of partial products `x, x w₁, x w₁ w₂, …` step from
`z` to `z * s` as many times, over all starting points `x`, as `s` occurs in `w`: each occurrence of
`s` gives this step for exactly one `x`. -/
@[to_additive
/-- For a word `w` in a finite additive group, the paths of partial sums `x, x + w₁, x + w₁ + w₂, …`
step from `z` to `z + s` as many times, over all starting points `x`, as `s` occurs in `w`: each
occurrence of `s` gives this step for exactly one `x`. -/]
theorem sum_count_consecutivePairs_scanl_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (z s : G) (w : List G) :
    ∑ x, (w.scanl (· * ·) x).consecutivePairs.count (z, z * s) = w.count s := by
  induction w with
  | nil => simp [consecutivePairs]
  | cons a t ih =>
    have hshift := Equiv.sum_comp (Equiv.mulRight a)
      fun x ↦ (t.scanl (· * ·) x).consecutivePairs.count (z, z * s)
    simp only [Equiv.coe_mulRight, ih] at hshift
    simp only [consecutivePairs_scanl_cons, count_cons, Finset.sum_add_distrib, hshift]
    congr 1
    rw [Finset.sum_eq_single z (by simp +contextual) (by simp)]
    simp

/-- An interval `[x, y]` with `x < y` that has no member of an increasing list in its interior and
lies between two of them is contained in exactly one of the intervals between consecutive members,
so multiplying over these a value that is `1` unless they contain it gives this value. The list may
have repetitions. -/
@[to_additive /-- An interval `[x, y]` with `x < y` that has no member of an increasing list in its
interior and lies between two of them is contained in exactly one of the intervals between
consecutive members, so summing over these a value that is `0` unless they contain it gives this
value. The list may have repetitions. -/]
theorem IsChain.prod_consecutivePairs_ite {α M : Type*} [LinearOrder α] [Monoid M]
    {l : List α} (hl : l.IsChain (· ≤ ·)) {x y : α} (hxy : x < y) (hx : ∃ v ∈ l, v ≤ x)
    (hy : ∃ v ∈ l, y ≤ v) (h : ∀ v ∈ l, ¬(x < v ∧ v < y)) (w : M) :
    (l.consecutivePairs.map fun p ↦ if p.1 ≤ x ∧ y ≤ p.2 then w else 1).prod = w := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [mem_singleton, exists_eq_left] at hx hy
      exact absurd (hxy.trans_le (hy.trans hx)) (lt_irrefl _)
    | cons b l =>
      have hc := List.isChain_cons_cons.1 hl
      have hpw := hl.pairwise
      simp only [pairwise_cons, mem_cons, forall_eq_or_imp] at hpw
      have hax : a ≤ x := by
        obtain ⟨v, hv, hvx⟩ := hx
        rcases mem_cons.1 hv with rfl | hv
        · exact hvx
        · rcases mem_cons.1 hv with rfl | hv
          · exact hc.1.trans hvx
          · exact (hpw.1.2 v hv).trans hvx
      rw [consecutivePairs_cons_cons, map_cons, prod_cons]
      by_cases hb : y ≤ b
      · rw [ite_eq_left ⟨hax, hb⟩, List.prod_eq_one, mul_one]
        intro z hz
        obtain ⟨p, hp, rfl⟩ := mem_map.1 hz
        refine ite_eq_right fun h' ↦ ?_
        have h1 : p.1 ∈ b :: l := (List.of_mem_zip hp).1
        have : b ≤ p.1 := by
          rcases mem_cons.1 h1 with h1 | h1
          · exact h1.ge
          · exact hpw.2.1 _ h1
        exact absurd (hxy.trans_le (hb.trans (this.trans h'.1))) (lt_irrefl _)
      · have hbx : b ≤ x := not_lt.1 fun hb' ↦ h b (by simp) ⟨hb', not_le.1 hb⟩
        rw [ite_eq_right fun h' ↦ hb h'.2, one_mul]
        refine ih hc.2 ⟨b, by simp, hbx⟩ ?_ fun v hv ↦ h v (mem_cons_of_mem a hv)
        obtain ⟨v, hv, hyv⟩ := hy
        rcases mem_cons.1 hv with rfl | hv
        · exact absurd (hxy.trans_le (hyv.trans hax)) (lt_irrefl _)
        · exact ⟨v, hv, hyv⟩

end List
