/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Logic.Equiv.Set

/-!
# Lists of subtype elements

This file records how forgetting subtype membership proofs from a list interacts with membership
and duplicate-freeness.

It also defines `List.filterSubtype`, which keeps the entries of a list lying in a set `S`, in
their original order, as a list of elements of `S`.

## Main definitions

* `List.filterSubtype`: the entries of a list lying in a set, as a list of subtype elements.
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

section FilterSubtype

variable (S : Set α) [DecidablePred (· ∈ S)]

/-- Keep the entries of `l` lying in `S`, in their original order, as elements of `S`. -/
def filterSubtype (l : List α) : List S :=
  l.filterMap fun a ↦ if ha : a ∈ S then some ⟨a, ha⟩ else none

/-- Restricting the empty list gives the empty list. -/
@[simp]
theorem filterSubtype_nil : ([] : List α).filterSubtype S = [] := by
  simp [filterSubtype]

/-- Restricting `a :: l` to `S` keeps `a` exactly when `a ∈ S`. -/
@[simp]
theorem filterSubtype_cons (a : α) (l : List α) :
    (a :: l).filterSubtype S =
      if ha : a ∈ S then ⟨a, ha⟩ :: l.filterSubtype S else l.filterSubtype S := by
  rw [filterSubtype, filterMap_cons]
  split_ifs <;> rfl

/-- Restriction to `S` distributes over concatenation. -/
@[simp]
theorem filterSubtype_append (l₁ l₂ : List α) :
    (l₁ ++ l₂).filterSubtype S = l₁.filterSubtype S ++ l₂.filterSubtype S :=
  filterMap_append

/-- Restriction to `S` distributes over `List.flatMap`. -/
theorem filterSubtype_flatMap {β : Type*} (l : List β) (f : β → List α) :
    (l.flatMap f).filterSubtype S = l.flatMap fun b ↦ (f b).filterSubtype S :=
  filterMap_flatMap

/-- Forgetting membership proofs of the restriction of `l` to `S` is filtering `l` by `S`. -/
@[simp]
theorem unattach_filterSubtype (l : List α) :
    (l.filterSubtype S).unattach = l.filter (· ∈ S) := by
  rw [unattach, filterSubtype, map_filterMap, ← filterMap_eq_filter]
  congr 1
  funext a
  by_cases ha : a ∈ S <;> simp [ha, Option.guard]

variable {S} in
/-- An element of `S` occurs in the restriction of `l` to `S` iff it occurs in `l`. -/
@[simp]
theorem mem_filterSubtype {l : List α} {x : S} : x ∈ l.filterSubtype S ↔ (x : α) ∈ l := by
  simp [filterSubtype, Subtype.ext_iff]

/-- Restricting to equal sets gives the same list, transported along `Set.equivOfEq`. -/
theorem map_filterSubtype_equivOfEq {S' : Set α} [DecidablePred (· ∈ S')] (hS : S = S')
    (l : List α) : (l.filterSubtype S).map (Set.equivOfEq hS) = l.filterSubtype S' := by
  subst hS
  have hrefl : Set.equivOfEq (rfl : S = S) = Equiv.refl S :=
    Equiv.ext fun x ↦ (Set.equivOfEq_apply rfl x).trans (Equiv.refl_apply x).symm
  rw [hrefl, Equiv.coe_refl, map_id]
  congr
  exact Subsingleton.elim _ _

variable {S} in
/-- Restricting to `S` a list of elements of a subset `T ⊆ S` gives that list, included into `S`. -/
theorem filterSubtype_unattach_of_subset {T : Set α} (hTS : T ⊆ S) (l : List T) :
    l.unattach.filterSubtype S = l.map (Set.inclusion hTS) := by
  rw [unattach, filterSubtype, filterMap_map, filterMap_eq_map_iff_forall_eq_some]
  intro x _
  simp [hTS x.property, Set.inclusion]

/-- Restricting to `S` a list of elements of `S` gives back that list. -/
@[simp]
theorem filterSubtype_unattach (l : List S) : l.unattach.filterSubtype S = l := by
  rw [filterSubtype_unattach_of_subset subset_rfl, Set.inclusion_eq_id, map_id]

variable {S} in
/-- Restricting to `S` a list of elements of a set `T` disjoint from `S` gives the empty list. -/
theorem filterSubtype_unattach_of_disjoint {T : Set α} (hST : _root_.Disjoint S T)
    (l : List T) : l.unattach.filterSubtype S = [] := by
  rw [unattach, filterSubtype, filterMap_map, filterMap_eq_nil_iff]
  intro x _
  simp [Set.disjoint_right.mp hST x.property]

end FilterSubtype

end List
