/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Iterate
import Mathlib.Order.Iterate

/-!
# Computing the reflexive transitive closure of a finite relation

For a decidable relation, compute all destinations reachable from a given source at once.
Starting from the singleton source, each round adds the successors of the current finset.
By `Finset.isFixedPt_iterate_of_card_le_card_add`, a number of rounds equal to the size of
the type suffices, even when the relation has cycles.
-/

public section

namespace Relation

variable {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]

/-- All points reachable from `a` by zero or more steps of `r`, computed by finite iteration. -/
@[expose] def reflTransGenFinset (a : α) : Finset α :=
  (fun s : Finset α ↦ s ∪ Finset.univ.filter fun y ↦ ∃ x ∈ s, r x y)^[Fintype.card α] {a}

/-- The computed finset represents the reflexive transitive closure at its source. -/
@[simp]
theorem mem_reflTransGenFinset {a b : α} : b ∈ reflTransGenFinset r a ↔ ReflTransGen r a b := by
  let step (s : Finset α) := s ∪ Finset.univ.filter fun y ↦ ∃ x ∈ s, r x y
  have grow (s : Finset α) : s ⊆ step s := Finset.subset_union_left
  have mem (s : Finset α) (y : α) : y ∈ step s ↔ y ∈ s ∨ ∃ x ∈ s, r x y := by simp [step]
  constructor
  · suffices ∀ n : ℕ, ∀ y ∈ step^[n] {a}, ReflTransGen r a y from this _ _
    intro n
    induction n with
    | zero => simp [ReflTransGen.refl]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro y hy
      rcases (mem _ _).mp hy with h | ⟨x, hx, hxy⟩
      · exact ih y h
      · exact (ih x hx).tail hxy
  · have fixed : step (reflTransGenFinset r a) = reflTransGenFinset r a :=
      Finset.isFixedPt_iterate_of_card_le_card_add grow (Nat.le_add_left _ _)
    intro h
    induction h with
    | refl => exact Function.id_le_iterate_of_id_le grow _ {a} (Finset.mem_singleton_self a)
    | tail _ hxy ih => exact fixed.subset ((mem _ _).mpr (.inr ⟨_, ih, hxy⟩))

end Relation
