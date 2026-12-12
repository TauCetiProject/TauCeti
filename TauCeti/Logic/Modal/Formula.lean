/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Data.Finset.Card

/-!
# Modal formulas and their subformulas

The primitive connectives are falsity, implication and necessity. Negation and possibility
expand into this syntax, so their subformulas include the intermediate formulas of the expansion.

* `TauCeti.Modal.Formula.size` counts constructor occurrences, including repeated variables.
* `TauCeti.Modal.Formula.subformulas` collects distinct subformulas for use in filtrations.
* `TauCeti.Modal.Formula.subformulas_subset_of_mem` gives closure under taking subformulas.
* `TauCeti.Modal.IsSubformulaClosed` expresses closure of a set under immediate subformulas.
* `TauCeti.Modal.Formula.isSubformulaClosed_subformulas` proves this for a single formula's
  subformulas.
* `TauCeti.Modal.Formula.card_subformulas_le` bounds their number by the size of the formula.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definitions 1.1–1.3, pp. 4–5, with the
  reduced set of primitives of the modal logic roadmap. See Definition 5.1, p. 78, for
  closure under subformulas.
* The finite-set construction and closure lemmas follow the propositional API in
  `TauCeti.Logic.Propositional.Formula`. Here necessity is primitive and variables count
  towards the size.
-/

public section

namespace TauCeti.Modal

/-- A propositional modal formula with variables in `α`. -/
inductive Formula (α : Type*) where
  /-- A propositional variable. -/
  | var (p : α)
  /-- Falsity. -/
  | bot
  /-- Material implication. -/
  | imp (φ ψ : Formula α)
  /-- Necessity. -/
  | box (φ : Formula α)
  deriving DecidableEq

namespace Formula

variable {α : Type*}

/-- Negation is implication to falsity. -/
def neg (φ : Formula α) : Formula α := imp φ bot

/-- Possibility is the dual of necessity. -/
def dia (φ : Formula α) : Formula α := (box φ.neg).neg

theorem neg_def (φ : Formula α) : φ.neg = imp φ bot := (rfl)

theorem dia_def (φ : Formula α) : φ.dia = (box φ.neg).neg := (rfl)

/-- The number of nodes of the syntax tree, counting each occurrence of each variable. -/
def size : Formula α → ℕ
  | var _ | bot => 1
  | imp φ ψ => φ.size + ψ.size + 1
  | box φ => φ.size + 1

@[simp] theorem size_var (p : α) : (var p).size = 1 := (rfl)

@[simp] theorem size_bot : (bot : Formula α).size = 1 := (rfl)

@[simp] theorem size_imp (φ ψ : Formula α) : (imp φ ψ).size = φ.size + ψ.size + 1 := (rfl)

@[simp] theorem size_box (φ : Formula α) : (box φ).size = φ.size + 1 := (rfl)

@[simp] theorem size_neg (φ : Formula α) : φ.neg.size = φ.size + 2 := (rfl)

@[simp] theorem size_dia (φ : Formula α) : φ.dia.size = φ.size + 5 := (rfl)

variable [DecidableEq α]

/-- The distinct subformulas of a formula, including the formula itself. -/
def subformulas : Formula α → Finset (Formula α)
  | var p => {var p}
  | bot => {bot}
  | imp φ ψ => insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | box φ => insert (box φ) φ.subformulas

@[simp] theorem subformulas_var (p : α) : (var p).subformulas = {var p} := (rfl)

@[simp] theorem subformulas_bot : (bot : Formula α).subformulas = {bot} := (rfl)

@[simp] theorem subformulas_imp (φ ψ : Formula α) :
    (imp φ ψ).subformulas = insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas) := (rfl)

@[simp] theorem subformulas_box (φ : Formula α) :
    (box φ).subformulas = insert (box φ) φ.subformulas := (rfl)

@[simp] theorem subformulas_neg (φ : Formula α) :
    φ.neg.subformulas = insert φ.neg (insert bot φ.subformulas) := by
  rw [neg_def, subformulas_imp, subformulas_bot, Finset.union_singleton]

@[simp] theorem subformulas_dia (φ : Formula α) :
    φ.dia.subformulas = insert φ.dia
      (insert (box φ.neg) (insert φ.neg (insert bot φ.subformulas))) := by
  rw [dia_def, subformulas_neg, subformulas_box, subformulas_neg]
  simp

/-- Every formula is a subformula of itself. -/
@[simp] theorem mem_subformulas_self (φ : Formula α) : φ ∈ φ.subformulas := by
  cases φ <;> simp

variable {φ ψ χ : Formula α}

/-- Taking subformulas of a subformula stays inside the original set. -/
theorem subformulas_subset_of_mem (h : ψ ∈ φ.subformulas) : ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | var | bot => simp_all
  | box φ ih =>
    rw [subformulas_box, Finset.mem_insert] at h
    rcases h with rfl | hm
    · exact Finset.Subset.refl _
    · exact (ih hm).trans (Finset.subset_insert _ _)
  | imp φ χ ihφ ihχ =>
    rw [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hφ | hχ
    · exact Finset.Subset.refl _
    · exact (ihφ hφ).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihχ hχ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- A boxed subformula contains its argument as a subformula. -/
theorem mem_subformulas_of_box_mem (h : box ψ ∈ φ.subformulas) : ψ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp)

/-- The antecedent of an implication occurring in a formula also occurs in it. -/
theorem mem_subformulas_of_imp_mem_left (h : imp ψ χ ∈ φ.subformulas) : ψ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp)

/-- The consequent of an implication occurring in a formula also occurs in it. -/
theorem mem_subformulas_of_imp_mem_right (h : imp ψ χ ∈ φ.subformulas) : χ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp)

/-- Each distinct subformula accounts for at least one node of the syntax tree. -/
theorem card_subformulas_le (φ : Formula α) : φ.subformulas.card ≤ φ.size := by
  induction φ with
  | var | bot => simp
  | box φ ih =>
    rw [subformulas_box, size_box]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
  | imp φ ψ ihφ ihψ =>
    rw [subformulas_imp, size_imp]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add ihφ ihψ)) 1)

end Formula

open Formula

variable {α : Type*}

/-- A set of formulas closed under taking immediate subformulas. -/
structure IsSubformulaClosed (Φ : Set (Formula α)) : Prop where
  /-- Both arguments of an implication belong to the set. -/
  mem_and_mem_of_imp_mem : ∀ {φ ψ}, imp φ ψ ∈ Φ → φ ∈ Φ ∧ ψ ∈ Φ
  /-- The argument of a necessity belongs to the set. -/
  mem_of_box_mem : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ

/-- The subformulas of a single formula form a subformula-closed set. -/
theorem Formula.isSubformulaClosed_subformulas [DecidableEq α] (φ : Formula α) :
    IsSubformulaClosed (φ.subformulas : Set (Formula α)) where
  mem_and_mem_of_imp_mem h :=
    ⟨mem_subformulas_of_imp_mem_left h, mem_subformulas_of_imp_mem_right h⟩
  mem_of_box_mem h := mem_subformulas_of_box_mem h

end TauCeti.Modal
