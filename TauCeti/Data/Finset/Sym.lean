/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Card

/-!
# Unordered pairs of elements of a finset

The finset `s.sym2` of unordered pairs with both entries in `s` commutes with intersections:
a pair has both entries in `s ∩ t` exactly when it has both entries in `s` and both in `t`
(`Finset.sym2_inter`). This is the finset form of Mathlib's `Set.sym2_inter`, and the analogue for
pairs of Mathlib's `Finset.sym_inter`. The non-diagonal pairs of `s`, the pairs of distinct
elements, are `C(#s, 2)` in number (`Finset.card_sym2_filter_not_isDiag`), and the non-diagonal
pairs of `s ∩ t` are those shared by `s` and `t` (`Finset.filter_sym2_not_isDiag_inter`). So `s`
and `t` share a pair of distinct elements exactly when they share at least two elements
(`Finset.disjoint_filter_sym2_not_isDiag_iff`).

The pairs of `s` that contain a given element `a` of `s` are the pairs `s(a, b)`, one for each `b`
in `s` (`Finset.filter_sym2_mem`).

For a set `s` of vertices of a graph, the non-diagonal pairs of `s` are the possible edges inside
`s`; these facts count the edges that two vertex sets share, for instance two triangles.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The unordered pairs with both entries in `s ∩ t` are the pairs with both entries in `s` and
both entries in `t`. -/
@[simp]
theorem sym2_inter (s t : Finset α) : (s ∩ t).sym2 = s.sym2 ∩ t.sym2 := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [mem_inter, mk_mem_sym2_iff]
  tauto

/-- The unordered pairs from `s` that contain an element `a` of `s` are the pairs `s(a, b)` for `b`
in `s`. -/
theorem filter_sym2_mem {s : Finset α} {a : α} (ha : a ∈ s) :
    {z ∈ s.sym2 | a ∈ z} = s.map (Sym2.mkEmbedding a) := by
  ext z
  simp only [mem_filter, mem_map, Sym2.mkEmbedding_apply]
  constructor
  · rintro ⟨hz, b, rfl⟩
    exact ⟨b, (mk_mem_sym2_iff.1 hz).2, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨mk_mem_sym2_iff.2 ⟨ha, hb⟩, Sym2.mem_mk_left a b⟩

/-- A finset `s` has `C(#s, 2)` unordered pairs of distinct elements. -/
theorem card_sym2_filter_not_isDiag (s : Finset α) :
    #{e ∈ s.sym2 | ¬e.IsDiag} = (#s).choose 2 := by
  rw [sym2_eq_image, Sym2.filter_image_mk_not_isDiag, Sym2.card_image_offDiag]

/-- The non-diagonal pairs of `s` lie off the diagonal. -/
theorem coe_filter_sym2_not_isDiag_subset_compl_diagSet (s : Finset α) :
    (({e ∈ s.sym2 | ¬e.IsDiag} : Finset (Sym2 α)) : Set (Sym2 α)) ⊆ Sym2.diagSetᶜ :=
  fun e he ↦ by simpa using (mem_filter.1 he).2

/-- The unordered pairs of distinct elements of `s ∩ t` are the pairs of distinct elements of `s`
that are also pairs of distinct elements of `t`. -/
theorem filter_sym2_not_isDiag_inter (s t : Finset α) :
    {e ∈ (s ∩ t).sym2 | ¬e.IsDiag} = {e ∈ s.sym2 | ¬e.IsDiag} ∩ {e ∈ t.sym2 | ¬e.IsDiag} := by
  rw [sym2_inter, filter_inter_distrib]

/-- Two finsets share no unordered pair of distinct elements exactly when they share at most one
element. -/
theorem disjoint_filter_sym2_not_isDiag_iff {s t : Finset α} :
    Disjoint {e ∈ s.sym2 | ¬e.IsDiag} {e ∈ t.sym2 | ¬e.IsDiag} ↔ #(s ∩ t) ≤ 1 := by
  rw [disjoint_iff_inter_eq_empty, ← filter_sym2_not_isDiag_inter, ← card_eq_zero,
    card_sym2_filter_not_isDiag, Nat.choose_eq_zero_iff]
  omega

end Finset
