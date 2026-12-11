/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Propositional.Tseitin

/-!
# The Plaisted–Greenbaum transformation

Starting at positive polarity, the encoding keeps just the defining implications needed
to propagate truth of the root down the formula. A model still restricts to a satisfying
assignment, although names of subformulas need no longer be uniquely determined.

## References

* D. A. Plaisted and S. Greenbaum, *A structure-preserving clause form translation*,
  Journal of Symbolic Computation 2 (1986), 293–304.
-/

public section

namespace TauCeti.Propositional.PropForm

variable {V : Type*} [DecidableEq V]

/-- Assert the root and generate its definitional clauses at positive polarity. -/
def plaistedGreenbaum (φ : PropForm V) : CNF (PropForm V) :=
  insert {(φ, true)} (φ.defClauses true)

/-- Expand the encoding as a root assertion and the positive definitions. -/
theorem plaistedGreenbaum_def (φ : PropForm V) :
    φ.plaistedGreenbaum = insert {(φ, true)} (φ.defClauses true) := (rfl)

/-- Every clause generated at positive polarity occurs in the full Tseitin encoding. -/
theorem plaistedGreenbaum_subset_tseitin (φ : PropForm V) : φ.plaistedGreenbaum ⊆ φ.tseitin := by
  rw [plaistedGreenbaum_def, tseitin_def]
  exact Finset.insert_subset_insert _ Finset.subset_union_left

/-- A model must assert the root and satisfy all definitions at positive polarity. -/
@[simp]
theorem models_plaistedGreenbaum_iff (σ : PropForm V → Bool) (φ : PropForm V) :
    Models σ φ.plaistedGreenbaum ↔ σ φ = true ∧ Models σ (φ.defClauses true) := by
  simp only [plaistedGreenbaum_def, Finset.coe_insert, models_insert, satisfies_singleton]

/-- Restrict a model of the encoding to obtain a satisfying assignment. -/
theorem eval_eq_true_of_models_plaistedGreenbaum {σ : PropForm V → Bool} {φ : PropForm V}
    (h : Models σ φ.plaistedGreenbaum) : φ.eval (σ ∘ var) = true := by
  obtain ⟨hφ, hd⟩ := (models_plaistedGreenbaum_iff σ φ).mp h
  exact eval_eq_of_models_defClauses σ true φ hd hφ

/-- Evaluation extends a satisfying assignment to a model of the encoding. -/
theorem models_plaistedGreenbaum_eval (τ : V → Bool) (φ : PropForm V) (hφ : φ.eval τ = true) :
    Models (fun ψ : PropForm V ↦ ψ.eval τ) φ.plaistedGreenbaum :=
  (models_tseitin_eval τ φ hφ).mono (Finset.coe_subset.mpr (plaistedGreenbaum_subset_tseitin φ))

/-- The Plaisted–Greenbaum transformation preserves satisfiability in both directions. -/
@[simp]
theorem satisfiable_plaistedGreenbaum_iff (φ : PropForm V) :
    TauCeti.Propositional.Satisfiable (φ.plaistedGreenbaum : Set (Clause (PropForm V))) ↔
      φ.Satisfiable := by
  simp only [TauCeti.Propositional.satisfiable_iff, PropForm.satisfiable_iff]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨σ ∘ var, eval_eq_true_of_models_plaistedGreenbaum h⟩,
    fun ⟨τ, h⟩ ↦ ⟨_, models_plaistedGreenbaum_eval τ φ h⟩⟩

/-- One root assertion and at most two clauses per connective or constant suffice. -/
theorem card_plaistedGreenbaum_le (φ : PropForm V) :
    φ.plaistedGreenbaum.card ≤ 2 * φ.size + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_defClauses_le true φ) 1)

end TauCeti.Propositional.PropForm
