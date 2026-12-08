/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Clause

/-!
# Horn clauses and conjunction of models

Horn clause models are closed under pointwise conjunction. A satisfiable set of Horn
clauses therefore admits the assignment making true exactly the variables true in every model.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*}

/-- A Horn clause contains at most one positive literal. -/
@[expose] def Clause.IsHorn (C : Clause V) : Prop :=
  ∀ ⦃v w : V⦄, (v, true) ∈ C → (w, true) ∈ C → v = w

variable {τ σ : V → Bool} {S : Set (Clause V)}

/-- Pointwise conjunction preserves models of a set of Horn clauses. -/
theorem Models.conj (hτ : Models τ S) (hσ : Models σ S)
    (hHorn : ∀ C ∈ S, C.IsHorn) : Models (fun v => τ v && σ v) S := by
  apply models_iff.mpr
  intro C hC
  obtain ⟨⟨v, b⟩, hv, hτv⟩ := satisfies_iff.mp (hτ.satisfies hC)
  cases b
  · exact satisfies_of_mem hv (by simp [hτv])
  · obtain ⟨⟨w, c⟩, hw, hσw⟩ := satisfies_iff.mp (hσ.satisfies hC)
    cases c
    · exact satisfies_of_mem hw (by simp [hσw])
    · have hvw := hHorn C hC hv hw
      subst w
      exact satisfies_of_mem hv (by simp [hτv, hσw])

/-- The assignment making a variable true exactly when every model makes it true. -/
@[expose] noncomputable def leastModel (S : Set (Clause V)) (v : V) : Bool := by
  classical
  exact decide (∀ τ : V → Bool, Models τ S → τ v = true)

/-- Every model lies above the assignment of variables true in all models. -/
theorem leastModel_le (hτ : Models τ S) : leastModel S ≤ τ := by
  classical
  intro v
  cases hv : leastModel S v
  · simp
  · have hall : ∀ σ : V → Bool, Models σ S → σ v = true := by
      simpa only [leastModel, decide_eq_true_eq] using hv
    simp [hall τ hτ]

/-- A satisfiable set of Horn clauses has its least assignment as a model. -/
theorem leastModel_models (hHorn : ∀ C ∈ S, C.IsHorn) (hSat : Satisfiable S) :
    Models (leastModel S) S := by
  classical
  obtain ⟨τ, hτ⟩ := satisfiable_iff.mp hSat
  apply models_iff.mpr
  intro C hC
  by_cases hneg : ∃ v : V, (v, false) ∈ C ∧ ∃ σ : V → Bool, Models σ S ∧ σ v = false
  · obtain ⟨v, hv, σ, hσ, hσv⟩ := hneg
    have hnot : ¬ ∀ ρ : V → Bool, Models ρ S → ρ v = true := by
      intro hall
      have hbad := hall σ hσ
      simp [hσv] at hbad
    exact satisfies_of_mem hv (by simp [leastModel, hnot])
  · obtain ⟨⟨v, b⟩, hv, hτv⟩ := satisfies_iff.mp (hτ.satisfies hC)
    cases b
    · exact (hneg ⟨v, hv, τ, hτ, hτv⟩).elim
    · have hall : ∀ σ : V → Bool, Models σ S → σ v = true := by
        intro σ hσ
        obtain ⟨⟨w, c⟩, hw, hσw⟩ := satisfies_iff.mp (hσ.satisfies hC)
        cases c
        · exact (hneg ⟨w, hw, σ, hσ, hσw⟩).elim
        · have hvw := hHorn C hC hv hw
          simpa only [hvw] using hσw
      exact satisfies_of_mem hv (by simpa only [leastModel, decide_eq_true_eq] using hall)

end TauCeti.Propositional
