/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card

/-!
# Formulas of propositional modal logic

`TauCeti.Modal.Formula α` is the basic modal language over an arbitrary type of variables.
Its primitive connectives are falsity, implication and necessity; negation and possibility
are defined from them. In particular, possibility contributes the subformulas of its expansion
as the negation of the necessity of a negation.

`Formula.subformulas` contains each syntactically distinct subformula once. It contains the
formula itself, is closed under taking subformulas, and has cardinality bounded by
`Formula.size`, the number of constructor occurrences. These facts supply the finite sets
used to filter Kripke models.

The syntax follows Richard Zach, *Boxes and Diamonds: An Open Introduction to Modal Logic*,
Fall 2025 edition, Definitions 1.1–1.3, pp. 4–5, with fewer primitive connectives and without
a countability assumption on the variables.
-/

public section

namespace TauCeti.Modal

/-- Formulas of the basic modal language over the propositional variables `α`. -/
inductive Formula (α : Type*)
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

/-- Possibility is the negation of the necessity of a negation. -/
def dia (φ : Formula α) : Formula α := neg (box (neg φ))

theorem neg_def (φ : Formula α) : φ.neg = imp φ bot := (rfl)

theorem dia_def (φ : Formula α) : φ.dia = neg (box (neg φ)) := (rfl)

/-- The number of constructor occurrences in a formula, including occurrences of variables. -/
def size : Formula α → ℕ
  | var _ => 1
  | bot => 1
  | imp φ ψ => φ.size + ψ.size + 1
  | box φ => φ.size + 1

@[simp]
theorem size_var (p : α) : (var p).size = 1 := (rfl)

@[simp]
theorem size_bot : (bot : Formula α).size = 1 := (rfl)

@[simp]
theorem size_imp (φ ψ : Formula α) : (imp φ ψ).size = φ.size + ψ.size + 1 := (rfl)

@[simp]
theorem size_box (φ : Formula α) : (box φ).size = φ.size + 1 := (rfl)

section DecidableEq

variable [DecidableEq α]

/-- The finite set of subformulas of a formula, including the formula itself. -/
def subformulas : Formula α → Finset (Formula α)
  | var p => {var p}
  | bot => {bot}
  | imp φ ψ => insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | box φ => insert (box φ) φ.subformulas

@[simp]
theorem subformulas_var (p : α) : (var p).subformulas = {var p} := (rfl)

@[simp]
theorem subformulas_bot : (bot : Formula α).subformulas = {bot} := (rfl)

@[simp]
theorem subformulas_imp (φ ψ : Formula α) :
    (imp φ ψ).subformulas = insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas) := (rfl)

@[simp]
theorem subformulas_box (φ : Formula α) :
    (box φ).subformulas = insert (box φ) φ.subformulas := (rfl)

/-- Every formula is one of its own subformulas. -/
@[simp]
theorem mem_subformulas_self (φ : Formula α) : φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- Every subformula of a subformula is a subformula of the original formula. -/
theorem subformulas_subset_of_mem {φ ψ : Formula α} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | var p | bot => simp_all
  | imp φ χ ihφ ihχ =>
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ihφ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihχ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box φ ih =>
    simp only [subformulas_box, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)

/-- The antecedent of any implication subformula is also a subformula. -/
theorem mem_subformulas_of_imp_mem_left {φ ψ χ : Formula α}
    (h : imp ψ χ ∈ φ.subformulas) : ψ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp)

/-- The consequent of any implication subformula is also a subformula. -/
theorem mem_subformulas_of_imp_mem_right {φ ψ χ : Formula α}
    (h : imp ψ χ ∈ φ.subformulas) : χ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp)

/-- The formula inside any necessity subformula is also a subformula. -/
theorem mem_subformulas_of_box_mem {φ ψ : Formula α}
    (h : box ψ ∈ φ.subformulas) : ψ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp)

/-- The number of distinct subformulas is at most the number of constructor occurrences. -/
theorem card_subformulas_le (φ : Formula α) : φ.subformulas.card ≤ φ.size := by
  induction φ with
  | var p | bot => simp
  | imp φ ψ ihφ ihψ =>
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add ihφ ihψ)) 1)
  | box φ ih =>
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

end DecidableEq

end Formula

end TauCeti.Modal
