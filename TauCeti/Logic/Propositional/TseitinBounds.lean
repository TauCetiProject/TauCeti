/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Propositional.Tseitin

/-!
# Size and shape of Tseitin clauses

The full transformation contributes at most three clauses per connective or constant
across both polarities, plus a unit asserting the root. Every clause has width at most
three, contains no complementary pair and uses only names of subformulas.
-/

public section

namespace TauCeti.Propositional.PropForm

variable {V : Type*} [DecidableEq V]

/-- Both polarities together use at most three defining clauses per connective or constant. -/
theorem card_defClauses_add_card_defClauses_le (φ : PropForm V) :
    (φ.defClauses true).card + (φ.defClauses false).card ≤ 3 * φ.size := by
  induction φ with
  | var => simp
  | tru | fls => simp
  | neg φ ih =>
    rw [defClauses_true_neg, defClauses_false_neg, size_neg]
    refine (Nat.add_le_add (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)).trans ?_
    omega
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    have h (b : Bool) := Finset.card_union_le (φ.defClauses b) (ψ.defClauses b)
    have ht := h true
    have hf := h false
    simp only [defClauses_true_and, defClauses_false_and, defClauses_true_or,
      defClauses_false_or, size_and, size_or]
    refine (Nat.add_le_add (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)).trans ?_
    first
    | refine (Nat.add_le_add_left (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) _).trans ?_
    | refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) _).trans ?_
    omega

/-- The Tseitin encoding uses at most three clauses per connective or constant
and one root assertion. -/
theorem card_tseitin_le (φ : PropForm V) : φ.tseitin.card ≤ 3 * φ.size + 1 := by
  rw [tseitin_def]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (card_defClauses_add_card_defClauses_le φ)) 1)

variable {φ : PropForm V} {C : Clause (PropForm V)} {b : Bool}

private theorem defClauses_shape (φ : PropForm V) (b : Bool) :
    ∀ C ∈ φ.defClauses b, C.card ≤ 3 ∧ ¬C.IsTautology := by
  have hpair {l k : Std.Sat.Literal (PropForm V)} :
      ({l, k} : Clause (PropForm V)).card ≤ 3 := Finset.card_le_two.trans (by decide)
  induction φ generalizing b with
  | var => simp
  | tru | fls => cases b <;> simp [Clause.isTautology_iff, Std.Sat.Literal.negate_mk]
  | neg φ ih =>
    cases b <;> simp only [defClauses_true_neg, defClauses_false_neg, Finset.forall_mem_insert,
      hpair, true_and]
    all_goals exact ⟨by simp [Clause.isTautology_iff, Std.Sat.Literal.negate_mk], ih _⟩
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    cases b <;> simp only [defClauses_true_and, defClauses_false_and, defClauses_true_or,
      defClauses_false_or, Finset.forall_mem_insert, Finset.forall_mem_union,
      hpair, Finset.card_le_three, true_and]
    all_goals
      have h₁ : and φ ψ ≠ φ := ne_of_apply_ne size (by rw [size_and]; omega)
      have h₂ : and φ ψ ≠ ψ := ne_of_apply_ne size (by rw [size_and]; omega)
      have h₃ : or φ ψ ≠ φ := ne_of_apply_ne size (by rw [size_or]; omega)
      have h₄ : or φ ψ ≠ ψ := ne_of_apply_ne size (by rw [size_or]; omega)
      simp_all [Clause.isTautology_iff, Std.Sat.Literal.negate_mk, ne_comm]

/-- Every defining clause has at most three literals. -/
theorem card_le_three_of_mem_defClauses (hC : C ∈ φ.defClauses b) : C.card ≤ 3 :=
  (defClauses_shape φ b C hC).1

/-- No defining clause contains complementary literals. -/
theorem not_isTautology_of_mem_defClauses (hC : C ∈ φ.defClauses b) : ¬C.IsTautology :=
  (defClauses_shape φ b C hC).2

/-- No clause in the full Tseitin transformation is tautological. -/
theorem not_isTautology_of_mem_tseitin (hC : C ∈ φ.tseitin) : ¬C.IsTautology := by
  rw [tseitin_def, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with rfl | h | h
  · simp [Clause.isTautology_iff, Std.Sat.Literal.negate_mk]
  · exact not_isTautology_of_mem_defClauses h
  · exact not_isTautology_of_mem_defClauses h

/-- Each Tseitin clause has width at most three. -/
theorem card_le_three_of_mem_tseitin (hC : C ∈ φ.tseitin) : C.card ≤ 3 := by
  rw [tseitin_def, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with rfl | h | h
  · simp
  · exact card_le_three_of_mem_defClauses h
  · exact card_le_three_of_mem_defClauses h

/-- Only subformulas occur as variables of the defining clauses. -/
theorem vars_defClauses_subset_subformulas (φ : PropForm V) (b : Bool) :
    (φ.defClauses b).vars ⊆ φ.subformulas := by
  induction φ generalizing b with
  | var => simp
  | tru | fls => cases b <;> simp
  | neg φ ih =>
    have h (c : Bool) : (φ.defClauses c).vars ⊆ insert (neg φ) φ.subformulas :=
      (ih c).trans (Finset.subset_insert ..)
    cases b <;> simp [Finset.insert_subset_iff, mem_subformulas_self, h]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    have h (χ : PropForm V) (c : Bool) :
        (φ.defClauses c).vars ∪ (ψ.defClauses c).vars ⊆
          insert χ (φ.subformulas ∪ ψ.subformulas) :=
      (Finset.union_subset_union (ihφ c) (ihψ c)).trans (Finset.subset_insert ..)
    cases b <;> simp [Finset.insert_subset_iff, mem_subformulas_self, h]

/-- Every name used by the full Tseitin encoding is a subformula. -/
theorem vars_tseitin_subset_subformulas (φ : PropForm V) : φ.tseitin.vars ⊆ φ.subformulas := by
  simp [tseitin_def, Finset.insert_subset_iff, Finset.union_subset_iff, mem_subformulas_self,
    vars_defClauses_subset_subformulas]

end TauCeti.Propositional.PropForm
