/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.List
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting orders of a finite set

Duplicate-free lists enumerating a finite set count its linear orders. Fixing either the
first or the last element leaves the factorial of one less than the cardinality. These
counts apply to local departure orders in enumeration of directed Eulerian circuits.
-/

public section

namespace Finset

variable {α : Type*}

/-- The number of duplicate-free lists enumerating a finite set is its cardinality factorial. -/
theorem natCard_nodup_lists (s : Finset α) :
    Nat.card {l : List α // l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ s} = s.card.factorial := by
  classical
  let t : Finset (List α) := ⟨Multiset.lists s.val, Multiset.lists_nodup_finset s⟩
  have ht (l : List α) : l ∈ t ↔ l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ s := by
    dsimp only [t]
    rw [Finset.mem_mk, ← s.coe_toList, Multiset.lists_coe, Multiset.mem_coe,
      List.mem_permutations]
    exact ⟨fun h ↦ ⟨h.nodup_iff.mpr s.nodup_toList, by intro a; simpa using (h.mem_iff (a := a))⟩,
      fun h ↦ List.perm_ext_iff_of_nodup h.1 s.nodup_toList |>.mpr (by simpa using h.2)⟩
  let := Fintype.subtype t ht
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype t ht]
  dsimp only [t]
  rw [Finset.card_mk, ← s.coe_toList, Multiset.lists_coe, Multiset.coe_card,
    List.length_permutations, length_toList]

/-- Fixing the first element of an order of a finite set leaves `(card - 1)!` choices. -/
theorem natCard_nodup_lists_head? (s : Finset α) {a : α} (ha : a ∈ s) :
    Nat.card {l : List α // l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ s) ∧ l.head? = some a} =
      (s.card - 1).factorial := by
  classical
  let f : {l : List α // l.Nodup ∧ ∀ b, b ∈ l ↔ b ∈ s.erase a} →
      {l : List α // l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ s) ∧ l.head? = some a} :=
    fun l ↦ ⟨a :: l.val, by
      refine ⟨List.nodup_cons.mpr ⟨?_, l.property.1⟩, ?_, rfl⟩
      · simp [l.property.2]
      · intro b
        simp only [List.mem_cons, l.property.2, mem_erase]
        grind⟩
  have hf : Function.Bijective f := by
    constructor
    · intro l m h
      exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2
    · rintro ⟨l, hn, hm, hh⟩
      cases l with
      | nil => simp at hh
      | cons b l =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst b
        refine ⟨⟨l, (List.nodup_cons.mp hn).2, fun b ↦ ?_⟩, rfl⟩
        have hnot := (List.nodup_cons.mp hn).1
        have := hm b
        simp only [List.mem_cons, mem_erase] at *
        grind
  rw [← Nat.card_congr (Equiv.ofBijective f hf), natCard_nodup_lists, card_erase_of_mem ha]

/-- Fixing the last element of an order of a finite set leaves `(card - 1)!` choices. -/
theorem natCard_nodup_lists_getLast? (s : Finset α) {a : α} (ha : a ∈ s) :
    Nat.card {l : List α // l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ s) ∧ l.getLast? = some a} =
      (s.card - 1).factorial := by
  let e : {l : List α // l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ s) ∧ l.getLast? = some a} ≃
      {l : List α // l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ s) ∧ l.head? = some a} :=
    { toFun := fun l ↦ ⟨l.val.reverse, by simpa using l.property⟩
      invFun := fun l ↦ ⟨l.val.reverse, by simpa using l.property⟩
      left_inv := fun l ↦ Subtype.ext (List.reverse_reverse _)
      right_inv := fun l ↦ Subtype.ext (List.reverse_reverse _) }
  exact (Nat.card_congr e).trans (natCard_nodup_lists_head? s ha)

/-- Allowing the last element to be any member of a subset multiplies the fixed-last count
by the cardinality of that subset. -/
theorem natCard_nodup_lists_getLast?_mem (s t : Finset α) (ht : t ⊆ s) :
    Nat.card {l : List α // l.Nodup ∧ (∀ b, b ∈ l ↔ b ∈ s) ∧
      ∃ a ∈ t, l.getLast? = some a} = t.card * (s.card - 1).factorial := by
  classical
  let O := {l : List α // l.Nodup ∧ ∀ b, b ∈ l ↔ b ∈ s}
  have hO : Finite O := Nat.finite_of_card_ne_zero (by
    rw [natCard_nodup_lists]
    exact Nat.factorial_ne_zero _)
  let f : t → Option α := fun a ↦ some a.val
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Option.some.inj h)
  let e := (Equiv.sigmaCongrLeft (β := fun a : Set.range f ↦
      {l : O // l.val.getLast? = a.val}) (Equiv.ofInjective f hf)).trans
    (Equiv.sigmaSubtypeFiberEquivSubtype (fun l : O ↦ l.val.getLast?)
      (p := fun l ↦ ∃ a ∈ t, l.val.getLast? = some a) (by
      intro l
      simp [Set.mem_range, f, Subtype.exists, eq_comm]))
  have hcard (a : t) : Nat.card {l : O // l.val.getLast? = f a} =
      (s.card - 1).factorial := by
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun l : List α ↦ l.Nodup ∧ ∀ b, b ∈ l ↔ b ∈ s)
      (fun l ↦ l.getLast? = f a))]
    simpa only [and_assoc] using natCard_nodup_lists_getLast? s (ht a.property)
  have he := Nat.card_congr
    (e.trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun l : List α ↦ l.Nodup ∧ ∀ b, b ∈ l ↔ b ∈ s)
      (fun l ↦ ∃ a ∈ t, l.getLast? = some a)))
  rw [Nat.card_sigma] at he
  simp only [Equiv.ofInjective_apply] at he
  simp_rw [hcard] at he
  simpa only [and_assoc, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, Nat.nsmul_eq_mul] using he.symm

end Finset
