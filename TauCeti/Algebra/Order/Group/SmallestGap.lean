/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Finset.Max

/-!
# A short gap in a finite set of an ordered group

If a finite set `s` with at least two elements lies in an interval `[a, b]` of a linearly
ordered additive group, then two of its elements `x < y` satisfy `(#s - 1) • (y - x) ≤ b - a`:
the `#s - 1` gaps between consecutive elements add up to at most `b - a`, so the shortest of them
is at most their average.

This is the pigeonhole step in the proof of the bound on weak elements in Tao and Vu's inverse
Littlewood–Offord theorem: many integers `j ∈ [-2k, 2k]` with `j z` close to a progression give
two of them at distance `O(k / #L)`, hence a small positive multiple of `z` close to a dilate of
the progression.

## Main results

* `Finset.exists_lt_card_sub_one_nsmul_sub_le`: the short gap.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, proof of Lemma 9.1.
-/

public section

namespace Finset

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- **Short gap.** A finite set `s` with at least two elements in the interval `[a, b]` of a
linearly ordered additive group has two elements `x < y` with `(#s - 1) • (y - x) ≤ b - a`. -/
theorem exists_lt_card_sub_one_nsmul_sub_le {s : Finset α} {a b : α}
    (hs : (s : Set α) ⊆ Set.Icc a b) (h : 1 < #s) :
    ∃ x ∈ s, ∃ y ∈ s, x < y ∧ (#s - 1) • (y - x) ≤ b - a := by
  classical
  induction s using Finset.induction_on_max generalizing b with
  | empty => simp at h
  | insert m s hlt ih =>
    have hm : m ∉ s := fun hm ↦ lt_irrefl m (hlt m hm)
    rw [card_insert_of_notMem hm] at h ⊢
    have hne : s.Nonempty := card_pos.1 (by omega)
    -- `M` is the largest element of `s`, the left neighbour of the new largest element `m`.
    set M := s.max' hne
    have hMs : M ∈ s := max'_mem s hne
    have haM : a ≤ M := (hs (by simp [hMs])).1
    have hmb : m ≤ b := (hs (by simp)).2
    have hgap : M - a + (m - M) ≤ b - a := by
      rw [add_comm, sub_add_sub_cancel]
      exact sub_le_sub_right hmb a
    obtain h1 | h1 := Nat.lt_or_ge 1 #s
    · obtain ⟨x, hx, y, hy, hxy, hk⟩ := ih (b := M)
        (fun z hz ↦ ⟨(hs (by simp [hz])).1, le_max' s z hz⟩) h1
      obtain ⟨k, hk'⟩ : ∃ k, #s = k + 1 := ⟨#s - 1, by omega⟩
      rw [hk', Nat.add_sub_cancel] at hk
      rw [hk', Nat.add_sub_cancel]
      -- Either the old short gap or the new gap `m - M` is the shorter one.
      obtain hle | hle := le_total (y - x) (m - M)
      · exact ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, hxy,
          (succ_nsmul (y - x) k).trans_le ((add_le_add hk hle).trans hgap)⟩
      · exact ⟨M, mem_insert_of_mem hMs, m, mem_insert_self m s, hlt M hMs,
          (succ_nsmul (m - M) k).trans_le
            ((add_le_add ((nsmul_le_nsmul_right hle k).trans hk) le_rfl).trans hgap)⟩
    · -- `s = {M}`, and the only gap is `m - M`.
      have h1' : #s = 1 := by omega
      refine ⟨M, mem_insert_of_mem hMs, m, mem_insert_self m s, hlt M hMs, ?_⟩
      rw [h1', Nat.add_sub_cancel, one_nsmul]
      exact sub_le_sub hmb haM

end Finset
