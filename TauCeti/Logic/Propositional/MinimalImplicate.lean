/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Clause

/-!
# Minimal implicates of a set of assignments

An implicate of a set of assignments `M` is a clause satisfied by every member of `M`.
Minimality is with respect to inclusion of clauses. We allow tautologies, so that taking
a minimal subclause requires no side condition.

Deleting a literal from a minimal implicate leaves a clause falsified by some member
of `M`. Under that assignment the deleted literal is the only true one in the clause.
This lets us read restrictions on the shape of the clause from closure properties of `M`.
For instance, if two distinct positive literals could each be made true on its own, the
conjunction of the two assignments would falsify the clause. The applications to
conjunction and majority are in `TauCeti.Logic.Propositional.Horn` and
`TauCeti.Logic.Propositional.TwoSat` respectively.

If `M` is finite, its minimal implicates have exactly `M` as their set of models, even
over infinitely many variables. For finitely many variables the minimal implicates
themselves form a finite CNF.
This includes the empty relation, whose only minimal implicate is the empty clause.
If the variable type is empty, the unique assignment belongs to the relation precisely
when the empty clause is absent.

Finiteness matters even if we allow infinitely many clauses. On the natural numbers,
consider the assignments with finite support. They are closed under both conjunction
and majority, but the constantly true assignment satisfies all their implicates.
Indeed, on the variables of any given clause it agrees with an assignment of finite
support.

## Main results

* `Clause.isMinimalImplicate_iff_forall_exists` characterizes minimality by the
  existence of these witnesses for a clause common to all assignments in `M`.
* `Clause.IsMinimalImplicate.exists_mem_forall_eq` supplies an assignment witnessing
  the necessity of a specified literal.
* `exists_isMinimalImplicate_not_satisfies` separates an assignment outside a finite
  relation from that relation.
* `exists_cnf_isMinimalImplicate` gives a common representation for the width and Horn
  restrictions on model sets.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} {M : Set (V → Bool)} {C : Clause V} {τ : V → Bool}

/-- A **minimal implicate** of `M` is a clause satisfied throughout `M` with no proper
subclause satisfied throughout `M`. -/
def Clause.IsMinimalImplicate (M : Set (V → Bool)) (C : Clause V) : Prop :=
  Minimal (fun D ↦ ∀ σ ∈ M, Satisfies σ D) C

/-- Minimal implicates are the inclusion-minimal clauses common to the assignments. -/
theorem Clause.isMinimalImplicate_iff :
    C.IsMinimalImplicate M ↔ Minimal (fun D ↦ ∀ σ ∈ M, Satisfies σ D) C := Iff.rfl

/-- Every member of `M` satisfies each minimal implicate of `M`. -/
theorem Clause.IsMinimalImplicate.satisfies (h : C.IsMinimalImplicate M) (hτ : τ ∈ M) :
    Satisfies τ C :=
  (isMinimalImplicate_iff.mp h).prop τ hτ

/-- A common clause is minimal exactly when each literal can be singled out by an
assignment in the relation. The common-clause condition also covers the empty clause,
for which the condition on individual literals is vacuous. -/
theorem Clause.isMinimalImplicate_iff_forall_exists :
    C.IsMinimalImplicate M ↔
      (∀ σ ∈ M, Satisfies σ C) ∧
      ∀ l ∈ C, ∃ σ ∈ M, ∀ k ∈ C, σ k.1 = k.2 → k = l := by
  classical
  -- Satisfaction is monotone in the clause, so it suffices to test single deletions.
  rw [isMinimalImplicate_iff,
    Finset.minimal_iff_forall_erase (fun _ _ h hsub σ hσ ↦ (h σ hσ).mono hsub)]
  refine and_congr_right' (forall₂_congr fun l _ ↦ ?_)
  push Not
  -- Falsifying the remaining clause means every true literal of C must equal l.
  simp only [satisfies_iff, Finset.mem_erase]
  grind

/-- Each literal in a minimal implicate is the only true literal of the clause under
some assignment in `M`. -/
theorem Clause.IsMinimalImplicate.exists_mem_forall_eq (h : C.IsMinimalImplicate M)
    {l : Literal V} (hl : l ∈ C) :
    ∃ σ ∈ M, ∀ k ∈ C, σ k.1 = k.2 → k = l :=
  (isMinimalImplicate_iff_forall_exists.mp h).2 l hl

/-! ## Separating assignments by clauses -/

/-- Each assignment outside a finite relation `M` falsifies some minimal implicate of `M`. -/
theorem exists_isMinimalImplicate_not_satisfies [Finite M] (hτ : τ ∉ M) :
    ∃ C : Clause V, C.IsMinimalImplicate M ∧ ¬Satisfies τ C := by
  classical
  -- Choose one variable distinguishing each member of M from τ.
  choose f hf using fun σ : M ↦ Function.ne_iff.mp (ne_of_mem_of_not_mem σ.property hτ)
  obtain ⟨D, hD⟩ := exists_clause_forall_satisfies_iff_ne (τ ∘ f)
  have hsat : ∀ σ ∈ M, Satisfies σ (D.relabel f) := by
    intro σ hσ
    rw [satisfies_relabel, hD, Function.ne_iff]
    simp only [Function.comp_apply]
    exact ⟨⟨σ, hσ⟩, hf ⟨σ, hσ⟩⟩
  -- Shrinking the relabelled clause preserves falsity at τ.
  obtain ⟨C, hCD, hC⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun C ↦ ∀ σ ∈ M, Satisfies σ C) _ hsat
  refine ⟨C, Clause.isMinimalImplicate_iff.mpr hC, fun h ↦ ?_⟩
  exact (hD _).mp (satisfies_relabel.mp (h.mono hCD)) rfl

/-- The models of the minimal implicates of a finite relation are precisely its members. -/
@[simp]
theorem models_setOfPred_isMinimalImplicate_iff [Finite M] :
    Models τ {C : Clause V | C.IsMinimalImplicate M} ↔ τ ∈ M := by
  constructor
  · intro h
    by_contra hτ
    obtain ⟨C, hC, hf⟩ := exists_isMinimalImplicate_not_satisfies hτ
    exact hf (h.satisfies (Set.mem_ofPred.mpr hC))
  · exact fun hτ ↦ models_iff.mpr fun _ hC ↦ (Set.mem_ofPred.mp hC).satisfies hτ

/-- Every relation on finitely many Boolean variables is represented by a finite formula
consisting of minimal implicates of the relation. -/
theorem exists_cnf_isMinimalImplicate [Finite V] (M : Set (V → Bool)) :
    ∃ F : CNF V, (∀ C ∈ F, C.IsMinimalImplicate M) ∧
      ∀ τ, Models τ (F : Set (Clause V)) ↔ τ ∈ M := by
  -- The powerset instance for finite clauses needs a Fintype on the literals.
  let _ := Fintype.ofFinite V
  have h := Set.toFinite {C : Clause V | C.IsMinimalImplicate M}
  refine ⟨h.toFinset, fun _ hC ↦ Set.mem_ofPred.mp (h.mem_toFinset.mp hC), fun τ ↦ ?_⟩
  rw [h.coe_toFinset, models_setOfPred_isMinimalImplicate_iff]

end TauCeti.Propositional
