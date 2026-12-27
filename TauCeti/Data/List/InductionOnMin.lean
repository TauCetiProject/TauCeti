/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.List.MinMax

/-!
# Splitting a list at its least entry

A nonempty list over a linear order can be written as `u ++ m :: v`, where `m` is the first
occurrence of the least entry: `m` is smaller than every entry of `u` and at most every entry of
`v` (`List.exists_eq_append_cons_forall_le`). Repeating this for `u` and `v` gives the induction
principle `List.induction_on_min`.

## References

* The two statements follow `exists_append_cons_of_ne_nil` and `nodup_induction` in
  `EnumerativeCombinatorics/Permutation/IncreasingTree.lean` of AxiomMath/EnumerativeCombinatorics
  by Colin Defant (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, where the entries
  are distinct natural numbers.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α]

/-- A nonempty list splits at the first occurrence of its least entry. -/
theorem exists_eq_append_cons_forall_le {l : List α} (hl : l ≠ []) :
    ∃ u m v, l = u ++ m :: v ∧ (∀ x ∈ u, m < x) ∧ ∀ x ∈ v, m ≤ x := by
  have hpos := length_pos_iff.2 hl
  obtain ⟨u, v, h, hu⟩ := eq_append_cons_of_mem (minimum_of_length_pos_mem hpos)
  refine ⟨u, _, v, h, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (minimum_of_length_pos_le_of_mem (h ▸ mem_append_left _ hx) hpos).lt_of_ne
      (ne_of_mem_of_not_mem hx hu).symm
  · exact minimum_of_length_pos_le_of_mem (h ▸ mem_append_right _ (mem_cons_of_mem _ hx)) hpos

/-- Induction on lists over a linear order: to prove a statement for every list, prove it for the
empty list, and for `u ++ m :: v` from the statements for `u` and `v` when `m` is smaller than every
entry of `u` and at most every entry of `v`. -/
@[elab_as_elim]
theorem induction_on_min {motive : List α → Prop} (l : List α) (nil : motive [])
    (append_cons : ∀ u m v, (∀ x ∈ u, m < x) → (∀ x ∈ v, m ≤ x) → motive u → motive v →
      motive (u ++ m :: v)) : motive l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases eq_or_ne l [] with rfl | hl
    · exact nil
    obtain ⟨u, m, v, rfl, hu, hv⟩ := exists_eq_append_cons_forall_le hl
    simp only [length_append, length_cons] at hn
    exact append_cons u m v hu hv (ih _ (by omega) u rfl) (ih _ (by omega) v rfl)

end List
