/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.List.MinMax

/-!
# Splitting a list at its least entry, or at its first least or greatest entry

A nonempty list over a linear order can be written as `u ++ m :: v`, where `m` is the first
occurrence of the least entry: `m` is smaller than every entry of `u` and at most every entry of
`v` (`List.exists_eq_append_cons_forall_le`). Repeating this for `u` and `v` gives the induction
principle `List.induction_on_min`.

It can also be written as `u ++ m :: v`, where `m` is the first entry which is a least or a greatest
entry of the list. Then every entry of `u` lies strictly between two entries of `m :: v`
(`List.exists_eq_append_cons_forall_le_or_forall_ge`). The induction principle for this splitting is
`List.induction_on_min_max`. Both induction principles are cases of `List.induction_on_append_cons`,
which splits lists of any type.

## References

* The statements on the least entry follow `exists_append_cons_of_ne_nil` and `nodup_induction` in
  `EnumerativeCombinatorics/Permutation/IncreasingTree.lean`, and the splitting at the first least
  or greatest entry follows `exists_minMaxTree_eq_node` in
  `EnumerativeCombinatorics/Permutation/CDIndex/MinMaxTree.lean`, of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, where the entries are distinct natural numbers.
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

/-- Induction on lists by splitting: if every nonempty list can be written as `u ++ m :: v` with
`P u m v`, then to prove a statement for every list, prove it for the empty list, and for
`u ++ m :: v` with `P u m v` from the statements for `u` and `v`. -/
@[elab_as_elim]
theorem induction_on_append_cons {β : Type*} {P : List β → β → List β → Prop}
    (split : ∀ l : List β, l ≠ [] → ∃ u m v, l = u ++ m :: v ∧ P u m v) {motive : List β → Prop}
    (l : List β) (nil : motive [])
    (append_cons : ∀ u m v, P u m v → motive u → motive v → motive (u ++ m :: v)) : motive l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases eq_or_ne l [] with rfl | hl
    · exact nil
    obtain ⟨u, m, v, rfl, h⟩ := split l hl
    simp only [length_append, length_cons] at hn
    exact append_cons u m v h (ih _ (by omega) u rfl) (ih _ (by omega) v rfl)

/-- Induction on lists over a linear order: to prove a statement for every list, prove it for the
empty list, and for `u ++ m :: v` from the statements for `u` and `v` when `m` is smaller than every
entry of `u` and at most every entry of `v`. -/
@[elab_as_elim]
theorem induction_on_min {motive : List α → Prop} (l : List α) (nil : motive [])
    (append_cons : ∀ u m v, (∀ x ∈ u, m < x) → (∀ x ∈ v, m ≤ x) → motive u → motive v →
      motive (u ++ m :: v)) : motive l :=
  induction_on_append_cons (fun _ ↦ exists_eq_append_cons_forall_le) l nil
    fun u m v h ↦ append_cons u m v h.1 h.2

/-- A nonempty list splits at its first entry `m` that is a least or a greatest entry of the list:
`m` is a least or a greatest entry of `m :: v`, where `v` is the rest of the list after `m`, and
every entry before `m` lies strictly between two entries of `m :: v`. -/
theorem exists_eq_append_cons_forall_le_or_forall_ge {l : List α} (hl : l ≠ []) :
    ∃ u m v, l = u ++ m :: v ∧ ((∀ x ∈ v, m ≤ x) ∨ ∀ x ∈ v, x ≤ m) ∧
      ∀ x ∈ u, (∃ y ∈ m :: v, y < x) ∧ ∃ y ∈ m :: v, x < y := by
  have hpos := length_pos_iff.2 hl
  have hmin := minimum_of_length_pos_mem hpos
  have hmax := maximum_of_length_pos_mem hpos
  have hle : ∀ x ∈ l, l.minimum_of_length_pos hpos ≤ x := fun x hx ↦
    minimum_of_length_pos_le_of_mem hx hpos
  have hge : ∀ x ∈ l, x ≤ l.maximum_of_length_pos hpos := fun x hx ↦
    le_maximum_of_length_pos_of_mem hx hpos
  obtain ⟨m, u, v, hu, hm, h, -⟩ := exists_of_eraseP
    (p := fun x ↦ (∀ y ∈ l, x ≤ y) ∨ ∀ y ∈ l, y ≤ x) hmin (decide_eq_true (.inl hle))
  exact ⟨u, m, v, h, by grind, by grind⟩

/-- Induction on lists over a linear order, splitting at the first least or greatest entry: to prove
a statement for every list, prove it for the empty list, and for `u ++ m :: v` from the statements
for `u` and `v` when `m` is a least or a greatest entry of `m :: v` and every entry of `u` lies
strictly between two entries of `m :: v`. -/
@[elab_as_elim]
theorem induction_on_min_max {motive : List α → Prop} (l : List α) (nil : motive [])
    (append_cons : ∀ u m v, ((∀ x ∈ v, m ≤ x) ∨ ∀ x ∈ v, x ≤ m) →
      (∀ x ∈ u, (∃ y ∈ m :: v, y < x) ∧ ∃ y ∈ m :: v, x < y) → motive u → motive v →
      motive (u ++ m :: v)) : motive l :=
  induction_on_append_cons (fun _ ↦ exists_eq_append_cons_forall_le_or_forall_ge) l nil
    fun u m v h ↦ append_cons u m v h.1 h.2

end List
