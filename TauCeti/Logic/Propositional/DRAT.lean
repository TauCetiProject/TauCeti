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
* `TauCeti.Propositional.exists_forall_isRUP_of_not_satisfiable`: an unsatisfiable set of clauses
  has a refutation that adds clauses with the reverse unit propagation property only.
* `TauCeti.Propositional.exists_isDRATProof_of_not_satisfiable`: an unsatisfiable formula has a
  DRAT proof of `add` steps only that reaches the empty clause.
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
theorem isDRATProof_map_add_of_isRUP {L : List (Clause V)}
    (h : ∀ L₁ C L₂, L = L₁ ++ C :: L₂ → IsRUP ((F : Set (Clause V)) ∪ {D | D ∈ L₁}) C) :
    IsDRATProof F (L.map .add) := by
  induction L generalizing F with
  | nil => simp
  | cons D L ih =>
    refine isDRATProof_cons_add.2 ⟨.inl ?_, ih fun L₁ C L₂ hL ↦ ?_⟩
    · simpa using h [] D L rfl
    · refine (h (D :: L₁) C L₂ (by rw [hL, List.cons_append])).mono_left fun E hE ↦ ?_
      simp only [Set.mem_union, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        Set.mem_ofPred_eq, List.mem_cons] at hE ⊢
      tauto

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

/-- A member `C` of a resolution derivation from `S` has the reverse unit propagation property
with respect to `S` together with the members that come after `C` in the list. -/
theorem IsDerivation.isRUP {S : Set (Clause V)} {L₁ L₂ : List (Clause V)}
    (h : IsDerivation S (L₁ ++ C :: L₂)) : IsRUP (S ∪ {D | D ∈ L₂}) C := by
  induction L₁ with
  | nil =>
    rw [List.nil_append] at h
    obtain ⟨hC | ⟨A, hA, B, hB, l, -, -, rfl⟩, -⟩ := isDerivation_cons_iff.1 h
    · exact isRUP_of_subset (.inl hC) subset_rfl
    · exact (isRUP_of_subset (Set.mem_union_right S hB) subset_rfl).resolve
        (.of_mem (Set.mem_union_right S hA)) l
  | cons D L₁ ih =>
    rw [List.cons_append] at h
    exact ih h.of_cons

/-- **Completeness of RUP refutations.** An unsatisfiable set `S` of clauses has a list `L` of
clauses that contains the empty clause, in which each clause has the reverse unit propagation
property with respect to `S` together with the clauses before it. -/
theorem exists_forall_isRUP_of_not_satisfiable {S : Set (Clause V)} (h : ¬ Satisfiable S) :
    ∃ L : List (Clause V), ∅ ∈ L ∧ ∀ L₁ C L₂, L = L₁ ++ C :: L₂ → IsRUP (S ∪ {D | D ∈ L₁}) C := by
  obtain ⟨L, hL, he, -⟩ := exists_isDerivation_of_not_satisfiable h
  refine ⟨L.reverse, List.mem_reverse.2 he, fun L₁ C L₂ hs ↦ ?_⟩
  rw [← List.reverse_reverse L, hs, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hL
  exact hL.isRUP.mono_left
    (Set.union_subset_union (Set.sep_subset _ _) fun D hD ↦ List.mem_reverse.1 hD)

/-- **Completeness of DRAT.** An unsatisfiable formula has a DRAT proof of `add` steps only that
reaches a formula with the empty clause. -/
theorem exists_isDRATProof_of_not_satisfiable (h : ¬ Satisfiable (F : Set (Clause V))) :
    ∃ L : List (Clause V), IsDRATProof F (L.map .add) ∧ ∅ ∈ applySteps F (L.map .add) := by
  obtain ⟨L, he, hL⟩ := exists_forall_isRUP_of_not_satisfiable h
  refine ⟨L, isDRATProof_map_add_of_isRUP hL, ?_⟩
  rw [applySteps_map_add]
  exact Finset.mem_union_right _ (List.mem_toFinset.2 he)

/-- A formula is unsatisfiable exactly when a DRAT proof from it reaches a formula with the empty
clause. -/
theorem not_satisfiable_iff_exists_isDRATProof :
    ¬ Satisfiable (F : Set (Clause V)) ↔ ∃ π, IsDRATProof F π ∧ ∅ ∈ applySteps F π := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hπ, he⟩ ↦ not_satisfiable_of_isDRATProof hπ he⟩
  obtain ⟨L, hL⟩ := exists_isDRATProof_of_not_satisfiable h
  exact ⟨L.map .add, hL⟩

/-- The step `add {¬a, ¬b}` from `{{a, b}}` is a RAT step on `¬a`, although the new formula has
fewer models: the assignment with `a` and `b` true is a model of `{{a, b}}` only. -/
example : IsDRATProof ({{(0, true), (1, true)}} : CNF (Fin 2)) [.add {(0, false), (1, false)}] ∧
    Models (fun _ ↦ true) (({{(0, true), (1, true)}} : CNF (Fin 2)) : Set (Clause (Fin 2))) ∧
    ¬ Models (fun _ ↦ true) (applySteps ({{(0, true), (1, true)}} : CNF (Fin 2))
      [.add {(0, false), (1, false)}] : Set (Clause (Fin 2))) := by
  refine ⟨isDRATProof_cons_add.2 ⟨.inr ⟨(0, false), ?_⟩, isDRATProof_nil _⟩, ?_, fun h ↦ ?_⟩
  · rw [Finset.coe_singleton, isRAT_singleton]
    exact ⟨by decide, fun _ ↦
      (Clause.isTautology_iff.2 ⟨(1, true), by decide, by decide⟩).isRUP⟩
  · rw [Finset.coe_singleton, models_singleton]
    exact satisfies_of_mem (l := (0, true)) (by simp) rfl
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
