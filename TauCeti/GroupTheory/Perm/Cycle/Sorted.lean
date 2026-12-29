/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Order.Bounds.Defs
import TauCeti.Data.List.Sort

/-!
# The increasing cycle through a finite set

Let `s = {b₁ < b₂ < ⋯ < bₖ}` be a finite set in a linear order. The permutation `s.sort.formPerm`,
Mathlib's `List.formPerm` of the increasing enumeration `Finset.sort` of `s`, is the cycle
`b₁ ↦ b₂ ↦ ⋯ ↦ bₖ ↦ b₁`. This file describes its values by the order of `s`.

## Main results

* `Finset.formPerm_sort_apply_mem_iff`: the cycle maps `s` to itself.
* `Finset.formPerm_sort_apply_eq_iff`: the cycle sends each point of `s` to the next point of `s` in
  increasing cyclic order.
* `Finset.isLeast_formPerm_sort_apply`: the cycle sends the greatest point of `s` to the least one.
* `Finset.strictMonoOn_formPerm_sort`: the cycle is strictly increasing on the points of `s` other
  than the greatest one.
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder α] {s : Finset α} {a x z : α}

/-- The increasing cycle through `s` preserves membership in `s`. -/
@[simp]
theorem formPerm_sort_apply_mem_iff : s.sort.formPerm x ∈ s ↔ x ∈ s := by
  rw [← mem_sort (· ≤ ·), List.formPerm_mem_iff_mem, mem_sort]

/-- The increasing cycle through `s` moves a point `x` of `s` to the next point of `s`, or, when `x`
is the last point of `s`, to the first point of `s`. -/
private theorem formPerm_sort_apply_spec (hx : x ∈ s) :
    (x < s.sort.formPerm x → ∀ w ∈ s, x < w → s.sort.formPerm x ≤ w) ∧
      (s.sort.formPerm x ≤ x → ∀ w ∈ s, s.sort.formPerm x ≤ w ∧ w ≤ x) := by
  have hl := sortedLT_sort s
  have hxl : x ∈ s.sort := (mem_sort _).2 hx
  simp only [← mem_sort (· ≤ ·) (s := s)]
  generalize s.sort = l at hl hxl ⊢
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxl
  rw [List.formPerm_apply_getElem _ hl.nodup]
  rcases (Nat.succ_le_of_lt hi).lt_or_eq with hi' | hi'
  · have h := hl.isLeast_inter_Ioi_getElem_succ hi'
    simp only [Nat.mod_eq_of_lt hi']
    exact ⟨fun _ w hw hlt => h.2 ⟨hw, hlt⟩, fun hle => absurd hle (not_le.2 h.1.2)⟩
  · have h := hl.sortedLE.isGreatest_getElem_of_not_succ_lt hi hi'.not_lt
    have h0 : (i + 1) % l.length = 0 := by rw [← Nat.succ_eq_add_one, hi', Nat.mod_self]
    simp only [h0]
    refine ⟨fun hlt => absurd (h.2 (List.getElem_mem _)) (not_le.2 hlt), fun _ w hw => ⟨?_, h.2 hw⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact hl.getElem_le_getElem_iff.2 (Nat.zero_le k)

/-- The increasing cycle through `s` sends a point `x` of `s` to the point `z` of `s` that follows
`x` in increasing cyclic order: either `x < z` and no point of `s` lies strictly between them, or
`z ≤ x` and `s` lies between `z` and `x`, so that `x` is the last and `z` the first point of `s`. -/
theorem formPerm_sort_apply_eq_iff (hx : x ∈ s) :
    s.sort.formPerm x = z ↔ z ∈ s ∧ (x < z → ∀ w ∈ s, x < w → z ≤ w) ∧
      (z ≤ x → ∀ w ∈ s, z ≤ w ∧ w ≤ x) := by
  have hy : s.sort.formPerm x ∈ s := formPerm_sort_apply_mem_iff.2 hx
  obtain ⟨hylt, hyle⟩ := formPerm_sort_apply_spec hx
  refine ⟨fun h => h ▸ ⟨hy, hylt, hyle⟩, fun ⟨hz, hlt, hle⟩ => ?_⟩
  rcases lt_or_ge x z with hxz | hzx <;> rcases lt_or_ge x (s.sort.formPerm x) with hxy | hyx
  · exact le_antisymm (hylt hxy z hz hxz) (hlt hxz _ hy hxy)
  · exact absurd (hyle hyx z hz).2 (not_le.2 hxz)
  · exact absurd (hle hzx _ hy).2 (not_le.2 hxy)
  · exact le_antisymm (hyle hyx z hz).1 (hle hzx _ hy).1

/-- The increasing cycle through `s` sends the greatest element of `s` to the least one. -/
theorem isLeast_formPerm_sort_apply (h : IsGreatest (s : Set α) a) :
    IsLeast (s : Set α) (s.sort.formPerm a) := by
  obtain ⟨hmem, -, hle⟩ := (formPerm_sort_apply_eq_iff (mem_coe.1 h.1)).1 rfl
  exact ⟨hmem, fun w hw => (hle (h.2 hmem) w hw).1⟩

/-- The increasing cycle through `s` is strictly increasing on `s` without its greatest element. -/
theorem strictMonoOn_formPerm_sort (h : IsGreatest (s : Set α) a) :
    StrictMonoOn s.sort.formPerm (s \ {a}) := by
  have key : ∀ x ∈ (s \ {a} : Set α), x < s.sort.formPerm x := fun x hx => by
    by_contra! hle
    have hmax := ((formPerm_sort_apply_eq_iff (mem_coe.1 hx.1)).1 rfl).2.2 hle
    exact hx.2 (h.unique ⟨hx.1, fun w hw => (hmax w hw).2⟩).symm
  intro x hx y hy hxy
  exact (((formPerm_sort_apply_eq_iff (mem_coe.1 hx.1)).1 rfl).2.1 (key x hx) y hy.1 hxy).trans_lt
    (key y hy)

end Finset
