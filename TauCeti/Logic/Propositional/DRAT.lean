/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Resolution.AsymmetricTautology
import TauCeti.Logic.Propositional.Resolution.Completeness

/-!
# Clausal proofs with deletion

A clausal proof from a formula `F` in conjunctive normal form is a list of steps, each of which
adds a clause to the current formula or deletes a clause from it. In a DRAT proof every added
clause has the reverse unit propagation property, or is a resolution asymmetric tautology, with
respect to the formula at that point; deletions need no check.

Each step of a DRAT proof preserves satisfiability, so a DRAT proof that reaches a formula with
the empty clause refutes `F`. Conversely, a resolution refutation of `F`, read from its oldest
clause, adds clauses with the reverse unit propagation property only. Thus a formula is
unsatisfiable exactly when it has a DRAT proof that reaches the empty clause.

## Main definitions

* `TauCeti.Propositional.ProofStep V`: a step `add C` or `delete C` of a clausal proof.
* `TauCeti.Propositional.applySteps F π`: the formula obtained from `F` along the steps `π`.
* `TauCeti.Propositional.IsDRATProof F π`: every clause that `π` adds has the reverse unit
  propagation property or is a resolution asymmetric tautology at that point.

## Main results

* `TauCeti.Propositional.satisfiable_applySteps`: a DRAT proof preserves satisfiability.
* `TauCeti.Propositional.not_satisfiable_of_isDRATProof`: a DRAT proof that reaches the empty
  clause refutes the formula.
* `TauCeti.Propositional.exists_forall_isRUP_of_not_satisfiable`: an unsatisfiable formula has a
  refutation that adds clauses with the reverse unit propagation property only.
* `TauCeti.Propositional.not_satisfiable_iff_exists_isDRATProof`: a formula is unsatisfiable
  exactly when a DRAT proof from it reaches the empty clause.

## References

* N. Wetzler, M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim: efficient checking and trimming
  using expressive clausal proofs*, SAT 2014, Section 3.
* L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp, *Efficient
  certified RAT verification*, CADE 2017, Section 2.
-/

public section

namespace TauCeti.Propositional

/-- A step of a clausal proof adds or deletes a clause. -/
inductive ProofStep (V : Type*)
  /-- Add the clause `C`. -/
  | add (C : Clause V)
  /-- Delete the clause `C`. -/
  | delete (C : Clause V)

variable {V : Type*} [DecidableEq V]

/-- The formula obtained from `F` by a list of proof steps. -/
def applySteps (F : CNF V) : List (ProofStep V) → CNF V
  | [] => F
  | .add C :: π => applySteps (insert C F) π
  | .delete C :: π => applySteps (F.erase C) π

/-- A DRAT proof from `F`: every added clause has the reverse unit propagation property or is a
resolution asymmetric tautology with respect to the formula at that point. -/
def IsDRATProof (F : CNF V) : List (ProofStep V) → Prop
  | [] => True
  | .add C :: π => (IsRUP (F : Set (Clause V)) C ∨ ∃ l, IsRAT (F : Set (Clause V)) C l) ∧
      IsDRATProof (insert C F) π
  | .delete C :: π => IsDRATProof (F.erase C) π

variable {F : CNF V} {C : Clause V} {π π₁ π₂ : List (ProofStep V)}

/-- The empty list of steps leaves the formula unchanged. -/
@[simp]
theorem applySteps_nil (F : CNF V) : applySteps F [] = F := by rw [applySteps]

/-- A step `add C` inserts `C`. -/
@[simp]
theorem applySteps_cons_add : applySteps F (.add C :: π) = applySteps (insert C F) π := by
  rw [applySteps]

/-- A step `delete C` erases `C`. -/
@[simp]
theorem applySteps_cons_delete : applySteps F (.delete C :: π) = applySteps (F.erase C) π := by
  rw [applySteps]

/-- The steps of a concatenation apply one list after the other. -/
theorem applySteps_append (F : CNF V) (π₁ π₂ : List (ProofStep V)) :
    applySteps F (π₁ ++ π₂) = applySteps (applySteps F π₁) π₂ := by
  induction π₁ generalizing F with
  | nil => rw [List.nil_append, applySteps_nil]
  | cons s π ih =>
    cases s <;> simp only [List.cons_append, applySteps_cons_add, applySteps_cons_delete, ih]

/-- A list of `add` steps adds its clauses to the formula. -/
theorem applySteps_map_add (F : CNF V) (L : List (Clause V)) :
    applySteps F (L.map .add) = F ∪ L.toFinset := by
  induction L generalizing F with
  | nil => simp
  | cons D L ih => simp [ih, Finset.insert_union]

/-- The empty list is a DRAT proof. -/
@[simp]
theorem isDRATProof_nil (F : CNF V) : IsDRATProof F [] := trivial

/-- A step `add C` needs `C` to have the reverse unit propagation property or to be a
resolution asymmetric tautology. -/
@[simp]
theorem isDRATProof_cons_add :
    IsDRATProof F (.add C :: π) ↔
      (IsRUP (F : Set (Clause V)) C ∨ ∃ l, IsRAT (F : Set (Clause V)) C l) ∧
        IsDRATProof (insert C F) π :=
  Iff.rfl

/-- A step `delete C` needs no check. -/
@[simp]
theorem isDRATProof_cons_delete :
    IsDRATProof F (.delete C :: π) ↔ IsDRATProof (F.erase C) π :=
  Iff.rfl

/-- A concatenation is a DRAT proof exactly when its first part is one and its second part is
one from the formula that the first part gives. -/
theorem isDRATProof_append :
    IsDRATProof F (π₁ ++ π₂) ↔ IsDRATProof F π₁ ∧ IsDRATProof (applySteps F π₁) π₂ := by
  induction π₁ generalizing F with
  | nil => simp only [List.nil_append, isDRATProof_nil, applySteps_nil, true_and]
  | cons s π ih =>
    cases s with
    | add D =>
      simp only [List.cons_append, isDRATProof_cons_add, applySteps_cons_add, ih, and_assoc]
    | delete D => simp only [List.cons_append, isDRATProof_cons_delete, applySteps_cons_delete, ih]

/-- A list of `add` steps is a DRAT proof when each added clause has the reverse unit
propagation property with respect to `F` together with the clauses added before it. -/
theorem isDRATProof_map_add {L : List (Clause V)}
    (h : ∀ L₁ C L₂, L = L₁ ++ C :: L₂ → IsRUP (applySteps F (L₁.map .add) : Set (Clause V)) C) :
    IsDRATProof F (L.map .add) := by
  induction L generalizing F with
  | nil => simp
  | cons D L ih =>
    refine isDRATProof_cons_add.2 ⟨.inl (h [] D L rfl), ih fun L₁ C L₂ hL ↦ ?_⟩
    simpa using h (D :: L₁) C L₂ (by rw [hL, List.cons_append])

/-- **Soundness of DRAT.** A DRAT proof from a satisfiable formula leads to a satisfiable
formula. -/
theorem satisfiable_applySteps {F : CNF V} {π : List (ProofStep V)} (h : IsDRATProof F π)
    (hF : Satisfiable (F : Set (Clause V))) :
    Satisfiable (applySteps F π : Set (Clause V)) := by
  induction π generalizing F with
  | nil => rwa [applySteps_nil]
  | cons s π ih =>
    cases s with
    | add D =>
      obtain ⟨hD, hπ⟩ := isDRATProof_cons_add.1 h
      rw [applySteps_cons_add]
      refine ih hπ ?_
      rw [Finset.coe_insert]
      obtain hR | ⟨l, hR⟩ := hD
      · obtain ⟨τ, hτ⟩ := satisfiable_iff.1 hF
        exact (models_insert.2 ⟨hR.entails.satisfies hτ, hτ⟩).satisfiable
      · exact hR.satisfiable_insert_iff.2 hF
    | delete D =>
      rw [applySteps_cons_delete]
      exact ih (isDRATProof_cons_delete.1 h)
        (hF.mono (Finset.coe_subset.2 (Finset.erase_subset D F)))

/-- A DRAT proof that reaches a formula with the empty clause refutes `F`. -/
theorem not_satisfiable_of_isDRATProof (h : IsDRATProof F π) (he : ∅ ∈ applySteps F π) :
    ¬ Satisfiable (F : Set (Clause V)) := fun hF ↦
  not_satisfiable_of_empty_mem (Finset.mem_coe.2 he) (satisfiable_applySteps h hF)

/-- Read from its oldest clause, a resolution derivation from a subset of `F` adds clauses with
the reverse unit propagation property with respect to `F` and the clauses before them. -/
theorem IsDerivation.isRUP_reverse {S : Set (Clause V)} {L : List (Clause V)}
    (hS : S ⊆ F) (hL : IsDerivation S L) :
    ∀ L₁ C L₂, L.reverse = L₁ ++ C :: L₂ →
      IsRUP (applySteps F (L₁.map .add) : Set (Clause V)) C := by
  have hmem : ∀ {L : List (Clause V)} {D}, D ∈ F ∨ D ∈ L →
      D ∈ (applySteps F (L.reverse.map .add) : Set (Clause V)) := fun hD ↦ by
    rw [Finset.mem_coe, applySteps_map_add]
    simpa using hD
  have step : ∀ {L : List (Clause V)} {D},
      (∀ L₁ C L₂, L.reverse = L₁ ++ C :: L₂ →
        IsRUP (applySteps F (L₁.map .add) : Set (Clause V)) C) →
      IsRUP (applySteps F (L.reverse.map .add) : Set (Clause V)) D →
      ∀ L₁ C L₂, (D :: L).reverse = L₁ ++ C :: L₂ →
        IsRUP (applySteps F (L₁.map .add) : Set (Clause V)) C := by
    intro L D ih hD L₁ C L₂ hs
    rw [List.reverse_cons] at hs
    rcases L₂.eq_nil_or_concat with rfl | ⟨L₃, E, rfl⟩
    · obtain ⟨rfl, h⟩ := List.append_inj' hs rfl
      rw [(List.cons.inj h).1] at hD
      exact hD
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hs
      exact ih L₁ C L₃ (List.append_inj' hs rfl).1
  induction hL with
  | nil =>
    intro L₁ C L₂ hs
    simp at hs
  | cons_of_mem hC _ ih => exact step ih (isRUP_of_subset (hmem (.inl (hS hC))) subset_rfl)
  | @cons_resolve A B l L _ hA hB _ _ ih =>
    exact step ih ((isRUP_of_subset (hmem (.inr hB)) subset_rfl).resolve
      (.of_mem (hmem (.inr hA))) l)

/-- **Completeness of RUP proofs.** An unsatisfiable formula `F` has a list `L` of clauses that
contains the empty clause, in which each clause has the reverse unit propagation property with
respect to `F` together with the clauses before it. -/
theorem exists_forall_isRUP_of_not_satisfiable (h : ¬ Satisfiable (F : Set (Clause V))) :
    ∃ L : List (Clause V), ∅ ∈ L ∧ ∀ L₁ C L₂, L = L₁ ++ C :: L₂ →
      IsRUP (applySteps F (L₁.map .add) : Set (Clause V)) C := by
  obtain ⟨L, hL, he, -⟩ := exists_isDerivation_of_not_satisfiable h
  exact ⟨L.reverse, List.mem_reverse.2 he, hL.isRUP_reverse (Set.sep_subset _ _)⟩

/-- A formula is unsatisfiable exactly when a DRAT proof from it reaches a formula with the empty
clause. -/
theorem not_satisfiable_iff_exists_isDRATProof :
    ¬ Satisfiable (F : Set (Clause V)) ↔ ∃ π, IsDRATProof F π ∧ ∅ ∈ applySteps F π := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hπ, he⟩ ↦ not_satisfiable_of_isDRATProof hπ he⟩
  obtain ⟨L, he, hL⟩ := exists_forall_isRUP_of_not_satisfiable h
  refine ⟨L.map .add, isDRATProof_map_add hL, ?_⟩
  rw [applySteps_map_add]
  exact Finset.mem_union_right _ (List.mem_toFinset.2 he)

/-- The step `add {¬a, ¬b}` from `{{a, b}}` is a RAT step on `¬a`, although the new formula has
fewer models: the assignment with `a` and `b` true is a model of `{{a, b}}` only. -/
example : IsDRATProof ({{(0, true), (1, true)}} : CNF (Fin 2)) [.add {(0, false), (1, false)}] ∧
    ¬ Models (fun _ ↦ true) (applySteps ({{(0, true), (1, true)}} : CNF (Fin 2))
      [.add {(0, false), (1, false)}] : Set (Clause (Fin 2))) := by
  refine ⟨isDRATProof_cons_add.2 ⟨.inr ⟨(0, false), ?_⟩, isDRATProof_nil _⟩, fun h ↦ ?_⟩
  · rw [Finset.coe_singleton, isRAT_singleton]
    exact ⟨by decide, fun _ ↦
      (Clause.isTautology_iff.2 ⟨(1, true), by decide, by decide⟩).isRUP⟩
  · obtain ⟨l, hl, hτ⟩ := satisfies_iff.1 (h.satisfies (C := {(0, false), (1, false)}) (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp at hτ

/-- The erasure of `{x, y}` from `{{x, y}, {¬x, y}, {x, ¬y}, {¬x, ¬y}}` leaves a satisfiable
formula: the assignment with `x` and `y` false is a model. Here `x` is `0` and `y` is `1`. -/
example :
    let F : CNF (Fin 2) := {{(0, true), (1, true)}, {(0, false), (1, true)},
      {(0, true), (1, false)}, {(0, false), (1, false)}}
    Satisfiable (applySteps F [.delete {(0, true), (1, true)}] : Set (Clause (Fin 2))) := by
  refine Models.satisfiable (τ := fun _ ↦ false) (models_iff.2 fun C hC ↦ ?_)
  rw [Finset.mem_coe, applySteps_cons_delete, applySteps_nil, Finset.mem_erase] at hC
  obtain ⟨hne, hC⟩ := hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact satisfies_of_mem (l := (0, false)) (by simp) rfl
  · exact satisfies_of_mem (l := (1, false)) (by simp) rfl
  · exact satisfies_of_mem (l := (0, false)) (by simp) rfl

/-- The list `[add {y}, add ∅]` refutes `{{x, y}, {¬x, y}, {x, ¬y}, {¬x, ¬y}}` with two RUP steps.
Here `x` is the variable `0` and `y` is the variable `1`. -/
example :
    let F : CNF (Fin 2) := {{(0, true), (1, true)}, {(0, false), (1, true)},
      {(0, true), (1, false)}, {(0, false), (1, false)}}
    IsDRATProof F [.add {(1, true)}, .add ∅] ∧ ∅ ∈ applySteps F [.add {(1, true)}, .add ∅] := by
  intro F
  have key (T : Set (Clause (Fin 2))) (b : Bool) (hu : UnitDerivable T {(1, b)})
      (hp : {(0, true), (1, !b)} ∈ T) (hn : {(0, false), (1, !b)} ∈ T) : UnitDerivable T ∅ := by
    have hx := hu.unit (.of_mem hp) (by cases b <;> decide)
    have hnx := hu.unit (.of_mem hn) (by cases b <;> decide)
    rw [Std.Sat.Literal.negate_mk] at hx hnx
    have hp : ({(0, true), (1, !b)} : Clause (Fin 2)).erase (1, !b) = {(0, true)} := by
      cases b <;> decide
    have hn : ({(0, false), (1, !b)} : Clause (Fin 2)).erase (1, !b) = {(0, false)} := by
      cases b <;> decide
    rw [hp] at hx
    rw [hn] at hnx
    simpa using hx.unit hnx (by decide)
  refine ⟨isDRATProof_cons_add.2 ⟨.inl ?_, isDRATProof_cons_add.2 ⟨.inl ?_, trivial⟩⟩, by simp⟩
  · refine (isRUP_def _ _).2 (key _ false (.of_mem (.inr ⟨(1, true), by simp, rfl⟩)) ?_ ?_) <;>
      exact .inl (by simp [F])
  · refine (isRUP_def _ _).2 (key _ true (.of_mem (.inl ?_)) (.inl ?_) (.inl ?_)) <;>
      simp [F]

end TauCeti.Propositional
