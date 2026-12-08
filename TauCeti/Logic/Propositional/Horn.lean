/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Clause

/-!
# Horn clauses and infima of models

Models of Horn clauses are closed under pointwise infima of nonempty families.
The infimum of all models of a satisfiable Horn clause set is consequently its least model.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*}

/-- A Horn clause contains at most one positive literal. -/
def Clause.IsHorn (C : Clause V) : Prop :=
  ∀ l ∈ C, ∀ m ∈ C, l.2 = true → m.2 = true → l.1 = m.1

namespace Clause

variable {C D : Clause V}

/-- The positive literals of a Horn clause have the same variable. -/
theorem isHorn_iff :
    C.IsHorn ↔ ∀ ⦃v w : V⦄, (v, true) ∈ C → (w, true) ∈ C → v = w := by
  constructor
  · intro h v w hv hw
    exact h (v, true) hv (w, true) hw rfl rfl
  · rintro h ⟨v, b⟩ hv ⟨w, c⟩ hw rfl rfl
    exact h hv hw

instance [DecidableEq V] : DecidablePred (IsHorn (V := V)) := fun C ↦
  inferInstanceAs (Decidable (∀ l ∈ C, ∀ m ∈ C, l.2 = true → m.2 = true → l.1 = m.1))

/-- Two positive literals of a Horn clause have the same variable. -/
theorem IsHorn.eq_of_mem (h : C.IsHorn) {v w : V}
    (hv : (v, true) ∈ C) (hw : (w, true) ∈ C) : v = w :=
  isHorn_iff.mp h hv hw

/-- The empty clause is Horn. -/
@[simp]
theorem isHorn_empty : (∅ : Clause V).IsHorn := by
  simp [isHorn_iff]

/-- A singleton clause is Horn. -/
@[simp]
theorem isHorn_singleton (l : Std.Sat.Literal V) : ({l} : Clause V).IsHorn := by
  refine isHorn_iff.mpr ?_
  intro v w hv hw
  exact congrArg Prod.fst ((Finset.mem_singleton.mp hv).trans
    (Finset.mem_singleton.mp hw).symm)

/-- Every subclause of a Horn clause is Horn. -/
theorem IsHorn.mono (h : C.IsHorn) (hDC : D ⊆ C) : D.IsHorn := by
  refine isHorn_iff.mpr ?_
  intro v w hv hw
  exact h.eq_of_mem (hDC hv) (hDC hw)

/-- A clause whose literals are all negative is Horn. -/
theorem isHorn_of_forall_snd_eq_false (h : ∀ l ∈ C, l.2 = false) : C.IsHorn := by
  refine isHorn_iff.mpr ?_
  intro v w hv _
  have := h (v, true) hv
  simp at this

/-- Satisfying assignments of a Horn clause are closed under nonempty infima. -/
theorem IsHorn.satisfies_sInf (h : C.IsHorn) {T : Set (V → Bool)}
    (hT : T.Nonempty) (hmodels : ∀ τ ∈ T, Satisfies τ C) : Satisfies (sInf T) C := by
  classical
  by_cases hneg : ∃ v : V, (v, false) ∈ C ∧ ∃ τ ∈ T, τ v = false
  · obtain ⟨v, hv, τ, hτ, hτv⟩ := hneg
    apply satisfies_of_mem hv
    cases hinf : sInf T v
    · rfl
    · have := (sInf_le hτ) v
      simp [hinf, hτv, Bool.le_iff_imp] at this
  · obtain ⟨τ, hτ⟩ := hT
    obtain ⟨⟨v, b⟩, hv, hτv⟩ := satisfies_iff.mp (hmodels τ hτ)
    cases b
    · exact (hneg ⟨v, hv, τ, hτ, hτv⟩).elim
    · have hall : ∀ σ ∈ T, σ v = true := by
        intro σ hσ
        obtain ⟨⟨w, c⟩, hw, hσw⟩ := satisfies_iff.mp (hmodels σ hσ)
        cases c
        · exact (hneg ⟨w, hw, σ, hσ, hσw⟩).elim
        · simpa only [h.eq_of_mem hv hw] using hσw
      apply satisfies_of_mem hv
      have hle : true ≤ sInf T v := by
        rw [sInf_apply]
        exact le_iInf fun σ ↦ by simp [hall σ.val σ.property]
      cases hinf : sInf T v <;> simp_all [Bool.le_iff_imp]

end Clause

variable {τ σ : V → Bool} {S : Set (Clause V)}

/-- Models of a Horn clause set are closed under nonempty infima. -/
theorem Models.sInf (hHorn : ∀ C ∈ S, C.IsHorn) {T : Set (V → Bool)}
    (hT : T.Nonempty) (hmodels : ∀ τ ∈ T, Models τ S) : Models (sInf T) S := by
  apply models_iff.mpr
  intro C hC
  exact (hHorn C hC).satisfies_sInf hT (fun τ hτ ↦ (hmodels τ hτ).satisfies hC)

/-- Models of a Horn clause set are closed under infima of nonempty indexed families. -/
theorem Models.iInf {ι : Sort*} [Nonempty ι] (f : ι → V → Bool)
    (hmodels : ∀ i, Models (f i) S) (hHorn : ∀ C ∈ S, C.IsHorn) :
    Models (⨅ i, f i) S := by
  classical
  have hT : (Set.range f).Nonempty := ⟨f (Classical.arbitrary ι), ⟨_, rfl⟩⟩
  simpa only [sInf_range] using Models.sInf hHorn hT (by
    rintro _ ⟨i, rfl⟩
    exact hmodels i)

/-- Pointwise intersection preserves models of a Horn clause set. -/
theorem Models.inf (hτ : Models τ S) (hσ : Models σ S)
    (hHorn : ∀ C ∈ S, C.IsHorn) : Models (τ ⊓ σ) S := by
  have hT : ({τ, σ} : Set (V → Bool)).Nonempty := ⟨τ, by simp⟩
  simpa only [sInf_pair] using Models.sInf hHorn hT (by
    intro ρ hρ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
    rcases hρ with rfl | rfl
    · exact hτ
    · exact hσ)

/-- A satisfiable Horn clause set has its infimum of models as its least model. -/
theorem infModels_models (hHorn : ∀ C ∈ S, C.IsHorn) (hSat : Satisfiable S) :
    Models (infModels S) S := by
  rw [infModels_def]
  exact Models.sInf hHorn (satisfiable_iff.mp hSat) (fun _ hτ ↦ hτ)

end TauCeti.Propositional
