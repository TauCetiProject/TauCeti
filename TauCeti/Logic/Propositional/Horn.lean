/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.MinimalImplicate
public import TauCeti.Logic.Propositional.UnitResolution

import TauCeti.Logic.Propositional.Propagation.Resolution

/-!
# Horn clauses and infima of models

Models of Horn clauses are closed under pointwise infima of nonempty families.
The infimum of all models of a satisfiable Horn clause set is consequently its least model.
By `infModels_eq_true_iff_unitDerivable`, its true variables are exactly those whose
positive unit clauses are unit derivable.

Over finitely many variables, closure under binary conjunction already suffices for
Horn definability.

* `Models.inf` gives closure under binary conjunction for any type of variables.
* `exists_cnf_isHorn_of_and_mem` represents any set of assignments on finitely many
  variables closed under conjunction by a finite set of Horn clauses.

We prove the converse by considering the minimal implicates of the relation.
This separates the Horn condition from the finiteness needed for the representation.
Two distinct positive literals in a minimal implicate would give two assignments
whose conjunction falsifies it.

For example, the two assignments `10` and `01` satisfy the disjunction of the two
variables, but their conjunction `00` falsifies it. Any Horn formula satisfied by
both assignments must also hold at `00`.

## References

* T. J. Schaefer, *The complexity of satisfiability problems*, STOC (1978), 216–226,
  for the classification of Boolean constraint problems.
* P. Gopalan, P. G. Kolaitis, E. Maneva and C. H. Papadimitriou, *The Connectivity of
  Boolean Satisfiability: Dichotomies and Structural Properties*,
  for the characterization of Horn relations by conjunction.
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
theorem isHorn_singleton (l : Literal V) : ({l} : Clause V).IsHorn := by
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
    exact (Pi.sInf_apply_eq_false_iff T v).2 ⟨τ, hτ, hτv⟩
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
      exact (Pi.sInf_apply_eq_true_iff T v).2 hall

end Clause

variable {τ σ : V → Bool} {S : Set (Clause V)}

/-- Models of a Horn clause set are closed under nonempty infima. -/
theorem models_sInf (hHorn : ∀ C ∈ S, C.IsHorn) {T : Set (V → Bool)}
    (hT : T.Nonempty) (hmodels : ∀ τ ∈ T, Models τ S) : Models (sInf T) S := by
  apply models_iff.mpr
  intro C hC
  exact (hHorn C hC).satisfies_sInf hT (fun τ hτ ↦ (hmodels τ hτ).satisfies hC)

/-- Models of a Horn clause set are closed under infima of nonempty indexed families. -/
theorem models_iInf {ι : Sort*} [Nonempty ι] (f : ι → V → Bool)
    (hmodels : ∀ i, Models (f i) S) (hHorn : ∀ C ∈ S, C.IsHorn) :
    Models (⨅ i, f i) S := by
  classical
  simpa only [sInf_range] using
    models_sInf hHorn (Set.range_nonempty f) (Set.forall_mem_range.mpr hmodels)

/-- Pointwise intersection preserves models of a Horn clause set. -/
theorem Models.inf (hτ : Models τ S) (hσ : Models σ S)
    (hHorn : ∀ C ∈ S, C.IsHorn) : Models (τ ⊓ σ) S := by
  simpa only [sInf_pair] using
    models_sInf (T := {τ, σ}) hHorn (Set.insert_nonempty τ {σ}) (by
      simpa only [Set.forall_mem_insert, Set.forall_mem_singleton] using And.intro hτ hσ)

/-- The infimum of the models of a satisfiable Horn clause set is itself a model. -/
theorem models_infModels (hHorn : ∀ C ∈ S, C.IsHorn) (hSat : Satisfiable S) :
    Models (infModels S) S := by
  rw [infModels_def]
  exact models_sInf hHorn (satisfiable_iff.mp hSat) (fun _ hτ ↦ hτ)

/-- A satisfiable Horn clause set has its infimum of models as its least model. -/
theorem isLeast_infModels (hHorn : ∀ C ∈ S, C.IsHorn) (hSat : Satisfiable S) :
    IsLeast {τ | Models τ S} (infModels S) :=
  ⟨models_infModels hHorn hSat, fun _ hτ ↦ infModels_le hτ⟩

/-- The least model of a satisfiable Horn clause set makes a variable true exactly when
its positive unit clause is unit derivable. -/
theorem infModels_eq_true_iff_unitDerivable [DecidableEq V] (hHorn : ∀ C ∈ S, C.IsHorn)
    (hSat : Satisfiable S) (v : V) : infModels S v = true ↔ UnitDerivable S {(v, true)} := by
  classical
  have hm := models_infModels hHorn hSat
  suffices infModels S v = true ↔ Propagated S ∅ (v, true) by
    simpa only [Set.image_empty, Set.union_empty] using this.trans propagated_iff_unitDerivable
  refine ⟨fun hv ↦ ?_, fun hp ↦ hp.apply_eq hm (by simp)⟩
  -- The assignment that sets just the propagated positive literals to true is a model.
  let σ := fun w ↦ decide (Propagated S ∅ (w, true))
  have hσ : Models σ S := by
    apply models_iff.mpr
    intro C hC
    by_contra hf
    rw [satisfies_iff] at hf
    push Not at hf
    -- If σ falsifies C, all its negative literals are false in every model.
    have hp (w : V) (hw : (w, false) ∈ C) : Propagated S ∅ (w, true) := by
      simpa [σ] using hf (w, false) hw
    -- The least model must then satisfy the unique positive literal, which propagates.
    obtain ⟨⟨w, b⟩, hw, he⟩ := satisfies_iff.mp (hm.satisfies hC)
    cases b
    · exact Bool.false_ne_true (he.symm.trans ((hp w hw).apply_eq hm (by simp)))
    · apply hf (w, true) hw
      apply decide_eq_true
      refine .unit hC hw ?_
      rintro ⟨u, _ | _⟩ hu hne
      · exact hp u hu
      · exact (hne (by simp [(hHorn C hC).eq_of_mem hu hw])).elim
  exact of_decide_eq_true ((infModels_eq_true_iff v).mp hv σ hσ)

/-! ## Horn formulas from closure under conjunction -/

/-- Every minimal implicate of a relation closed under pointwise conjunction is Horn,
even over an infinite type of variables. Here `InfClosed M` means that `fun v ↦ σ v && τ v`
belongs to `M` for all `σ` and `τ` in `M`. -/
theorem Clause.IsMinimalImplicate.isHorn_of_and_mem {M : Set (V → Bool)} {C : Clause V}
    (h : C.IsMinimalImplicate M) (hM : InfClosed M) : C.IsHorn := by
  refine Clause.isHorn_iff.mpr ?_
  intro v w hv hw
  obtain ⟨σ, hσ, hσv⟩ := h.exists_mem_forall_eq hv
  obtain ⟨τ, hτ, hτw⟩ := h.exists_mem_forall_eq hw
  obtain ⟨⟨u, b⟩, hu, ht⟩ := satisfies_iff.mp (h.satisfies (hM hσ hτ))
  rw [Pi.inf_apply, Bool.min_eq_and] at ht
  cases b
  · -- A negative literal true in the conjunction is true in at least one input.
    rcases Bool.and_eq_false_iff.mp ht with hs | ht
    · exact nomatch hσv _ hu hs
    · exact nomatch hτw _ hu ht
  · -- A positive literal must be true in both inputs.
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp ht
    exact congrArg Prod.fst ((hσv _ hu hs).symm.trans (hτw _ hu ht))

/-- Every set of assignments on finitely many variables closed under pointwise conjunction
is exactly the model set of a Horn CNF. Here `InfClosed M` means that `fun v ↦ σ v && τ v`
belongs to `M` for all `σ` and `τ` in `M`. -/
theorem exists_cnf_isHorn_of_and_mem [Finite V] (M : Set (V → Bool)) (hM : InfClosed M) :
    ∃ F : CNF V, (∀ C ∈ F, C.IsHorn) ∧ ∀ τ, Models τ (F : Set (Clause V)) ↔ τ ∈ M := by
  obtain ⟨F, hF, hmodels⟩ := exists_cnf_isMinimalImplicate M
  exact ⟨F, fun C hC ↦ (hF C hC).isHorn_of_and_mem hM, hmodels⟩

end TauCeti.Propositional
