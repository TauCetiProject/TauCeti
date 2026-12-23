/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Nodup

/-!
# Lists of subtype elements

This file records how forgetting subtype membership proofs from a list interacts with membership
and duplicate-freeness, and defines `List.subtype p l`, the entries of `l` satisfying a decidable
predicate `p` as a list of elements of `Subtype p`, the list analogue of `Finset.subtype`.
-/

public section

namespace List

variable {α : Type*} {p : α → Prop}

/-- An element of a subtype occurs in a list exactly when its value occurs in the list with
membership proofs forgotten. -/
theorem val_mem_unattach_iff (a : Subtype p) (l : List (Subtype p)) :
    (a : α) ∈ l.unattach ↔ a ∈ l := by
  rw [mem_unattach]
  constructor
  · rintro ⟨_, h⟩
    simpa using h
  · intro h
    exact ⟨a.property, h⟩

/-- Forgetting membership proofs preserves and reflects duplicate-freeness. -/
@[simp]
theorem nodup_unattach_iff (l : List (Subtype p)) : l.unattach.Nodup ↔ l.Nodup := by
  rw [unattach, nodup_map_iff Subtype.val_injective]

section Subtype

variable (p : α → Prop) [DecidablePred p]

/-- The entries of `l` satisfying `p`, in their original order, as elements of `Subtype p`. This
is the list analogue of `Finset.subtype`. -/
protected def subtype (l : List α) : List (Subtype p) :=
  l.filterMap fun a ↦ if ha : p a then some ⟨a, ha⟩ else none

@[simp]
theorem subtype_nil : ([] : List α).subtype p = [] := by
  simp [List.subtype]

/-- `a :: l` keeps `a` exactly when `p a` holds. -/
@[simp]
theorem subtype_cons (a : α) (l : List α) :
    (a :: l).subtype p = if ha : p a then ⟨a, ha⟩ :: l.subtype p else l.subtype p := by
  rw [List.subtype, filterMap_cons]
  split_ifs <;> rfl

@[simp]
theorem subtype_append (l₁ l₂ : List α) :
    (l₁ ++ l₂).subtype p = l₁.subtype p ++ l₂.subtype p :=
  filterMap_append

theorem subtype_flatMap {β : Type*} (l : List β) (f : β → List α) :
    (l.flatMap f).subtype p = l.flatMap fun b ↦ (f b).subtype p :=
  filterMap_flatMap

/-- Forgetting the membership proofs of `l.subtype p` gives `l.filter p`. -/
@[simp]
theorem unattach_subtype (l : List α) : (l.subtype p).unattach = l.filter p := by
  rw [unattach, List.subtype, map_filterMap, ← filterMap_eq_filter]
  congr 1
  funext a
  by_cases ha : p a <;> simp [ha, Option.guard]

variable {p} in
@[simp]
theorem mem_subtype {l : List α} {x : Subtype p} : x ∈ l.subtype p ↔ (x : α) ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [subtype_cons, mem_cons]
    split_ifs with ha
    · rw [mem_cons, ih, Subtype.ext_iff]
    · rw [ih, or_iff_right]
      rintro rfl
      exact ha x.property

/-- Restricting a list of elements of `Subtype p` to `p` gives back that list. -/
@[simp]
theorem subtype_unattach (l : List (Subtype p)) : l.unattach.subtype p = l := by
  induction l with
  | nil => simp
  | cons x l ih => simp [x.property, ih]

variable {p} in
/-- Restricting to `p` a list of elements satisfying a predicate `q` disjoint from `p` gives the
empty list. -/
theorem subtype_unattach_eq_nil {q : α → Prop} (hpq : ∀ a, q a → ¬p a) (l : List (Subtype q)) :
    l.unattach.subtype p = [] := by
  induction l with
  | nil => simp
  | cons x l ih => simp [hpq x x.property, ih]

end Subtype

/-- Restricting to `q j` the concatenation of lists lying in subtypes `q a` along a duplicate-free
list `l` keeps `f j` if `j ∈ l` and is empty otherwise, provided `q a` is disjoint from `q j` for
all other `a ∈ l`. -/
theorem subtype_flatMap_unattach {β : Type*} [DecidableEq β] {q : β → α → Prop}
    (f : ∀ a, List (Subtype (q a))) (j : β) [DecidablePred (q j)] {l : List β} (hl : l.Nodup)
    (hq : ∀ a ∈ l, a ≠ j → ∀ x, q a x → ¬q j x) :
    (l.flatMap fun a ↦ (f a).unattach).subtype (q j) = if j ∈ l then f j else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [nodup_cons] at hl
    rw [flatMap_cons, subtype_append, ih hl.2 fun b hb ↦ hq b (mem_cons_of_mem a hb)]
    obtain rfl | hne := eq_or_ne a j
    · simp [hl.1]
    · rw [subtype_unattach_eq_nil (hq a mem_cons_self hne)]
      simp [Ne.symm hne]

end List
