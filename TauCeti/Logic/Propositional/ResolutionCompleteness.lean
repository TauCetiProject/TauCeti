/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Propositional.Resolution
import TauCeti.Logic.Propositional.Compactness
import TauCeti.Logic.Propositional.DavisPutnam

/-!
# Resolution completeness and subsumption

To derive a subclause of a non-tautological consequence `C`, eliminate just the variables
outside `C`. An assignment falsifying `C` must falsify some remaining clause. That clause
is contained in `C`, since on each remaining variable there is just one false literal.
Tracing it back through the eliminations gives a derivation without tautologies. Compactness
reduces the argument for arbitrary clause sets to the finite case.

## Main results

* `TauCeti.Propositional.exists_derivable_subset_of_entails` is the subsumption theorem.
* `TauCeti.Propositional.not_satisfiable_iff_derivable_empty` gives refutational completeness.
* `TauCeti.Propositional.exists_isDerivation_of_not_satisfiable` gives a refutation without
  tautologies, even among its premises.
* `TauCeti.Propositional.Derivable.empty_sdiff_singleton_of_ssubset` allows deletion of a
  subsumed clause.

## References

* J. A. Robinson, *A machine-oriented logic based on the resolution principle*, J. ACM **12**
  (1965), 23–41, for resolution completeness.
* R. C. T. Lee, *A completeness theorem and a computer program for finding theorems derivable
  from given axioms*, PhD thesis (1967), for subsumption.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {S : Set (Clause V)} {C D : Clause V}

private def HasDerivationWithoutTautologies (S : Set (Clause V)) (C : Clause V) : Prop :=
  ∃ L, IsDerivation {D ∈ S | ¬ D.IsTautology} L ∧ C ∈ L ∧ ∀ D ∈ L, ¬ D.IsTautology

/-- In a Davis–Putnam step any complementary pair in a parent survives in the resolvent.
Thus a non-tautological conclusion only needs non-tautological parents. -/
private theorem lift_eliminate {F : CNF V} {v : V}
    (hF : ∀ D ∈ F, ¬ D.IsTautology → HasDerivationWithoutTautologies S D)
    (hC : C ∈ F.eliminate v) (hnt : ¬ C.IsTautology) : HasDerivationWithoutTautologies S C := by
  obtain ⟨h, -⟩ | ⟨A, hA, ha, ha', B, hB, hb, hb', rfl⟩ := CNF.mem_eliminate.1 hC
  · exact hF _ h hnt
  have hparents : ¬ A.IsTautology ∧ ¬ B.IsTautology := by
    simp only [Clause.isTautology_iff, mem_resolve, Std.Sat.Literal.negate_mk,
      Bool.not_true] at hnt ⊢
    grind [Std.Sat.Literal.negate_negate, Std.Sat.Literal.negate_mk]
  obtain ⟨L, hL, hAL, htL⟩ := hF A hA hparents.1
  obtain ⟨M, hM, hBM, htM⟩ := hF B hB hparents.2
  refine ⟨_, (hL.append hM).cons_resolve (List.mem_append_left _ hAL)
    (List.mem_append_right _ hBM) ha hb, List.mem_cons_self, ?_⟩
  simp only [List.forall_mem_cons, List.forall_mem_append]
  exact ⟨hnt, htL, htM⟩

/-- Eliminate variables outside the target clause while retaining derivations of every
non-tautological clause that remains. -/
private theorem exists_subset_of_entails_finset {F : CNF V} (h : Entails F C)
    (hnt : ¬ C.IsTautology)
    (hF : ∀ D ∈ F, ¬ D.IsTautology → HasDerivationWithoutTautologies S D) :
    ∃ D ⊆ C, HasDerivationWithoutTautologies S D := by
  induction F using (measure fun G : CNF V ↦ G.vars.card).wf.induction with
  | h F ih =>
    by_cases hvars : F.vars ⊆ C.vars
    · obtain ⟨τ, hτ⟩ := not_forall.1 (mt Clause.isTautology_iff_forall_satisfies.2 hnt)
      have hn : ¬ Models τ F := fun hm ↦ hτ (h.satisfies hm)
      rw [models_iff] at hn
      push Not at hn
      obtain ⟨D, hD, hnD⟩ := hn
      refine ⟨D, ?_, hF D hD fun ht ↦ hnD (ht.satisfies τ)⟩
      rintro ⟨v, b⟩ hb
      obtain ⟨c, hc⟩ := Clause.mem_vars.1 (hvars (CNF.subset_vars_of_mem hD
        (Clause.mem_vars_of_mem hb)))
      have h₁ : τ v ≠ b := fun he ↦ hnD (satisfies_of_mem hb he)
      have h₂ : τ v ≠ c := fun he ↦ hτ (satisfies_of_mem hc he)
      rw [(Bool.eq_not_of_ne h₁.symm).trans (Bool.eq_not_of_ne h₂.symm).symm]
      exact hc
    · obtain ⟨v, hv, hvC⟩ := Finset.not_subset.1 hvars
      have h' : Entails (F.eliminate v) C := by
        refine entails_iff.2 fun τ hτ ↦ ?_
        obtain ⟨b, hb⟩ := models_eliminate_iff.1 hτ
        exact (satisfies_update_iff_of_notMem_vars hvC).1 (h.satisfies hb)
      exact ih _ (CNF.card_vars_eliminate_lt hv) h' fun _ hD ↦ lift_eliminate hF hD

/-- **Subsumption without tautologies.** If `S` entails a non-tautological clause `C`, a
subclause of `C` has a resolution derivation from the non-tautological clauses of `S` in
which every intermediate clause is non-tautological. -/
theorem exists_isDerivation_subset_of_entails (h : Entails S C) (hnt : ¬ C.IsTautology) :
    ∃ D ⊆ C, ∃ L, IsDerivation {E ∈ S | ¬ E.IsTautology} L ∧ D ∈ L ∧
      ∀ E ∈ L, ¬ E.IsTautology := by
  obtain ⟨F, hFS, hF⟩ := entails_iff_exists_finset.1 h
  refine exists_subset_of_entails_finset hF hnt fun D hD hn ↦ ?_
  exact ⟨[D], .cons_of_mem ⟨hFS hD, hn⟩ .nil, by simp, by simpa⟩

/-- **Lee's subsumption theorem.** A non-tautological consequence of `S` contains a clause
derivable from `S` by resolution. -/
theorem exists_derivable_subset_of_entails (h : Entails S C) (hnt : ¬ C.IsTautology) :
    ∃ D ⊆ C, Derivable S D := by
  obtain ⟨D, hD, L, hL, hm, -⟩ := exists_isDerivation_subset_of_entails h hnt
  exact ⟨D, hD, (hL.derivable hm).mono (Set.sep_subset _ _)⟩

/-- Every unsatisfiable clause set has a refutation containing no tautological clause
and using only non-tautological premises. -/
theorem exists_isDerivation_of_not_satisfiable (h : ¬ Satisfiable S) :
    ∃ L, IsDerivation {D ∈ S | ¬ D.IsTautology} L ∧ ∅ ∈ L ∧ ∀ D ∈ L, ¬ D.IsTautology := by
  simpa using exists_isDerivation_subset_of_entails
    (not_satisfiable_iff_entails_empty.1 h) Clause.not_isTautology_empty

/-- **Refutational completeness of resolution.** A clause set is unsatisfiable exactly when
it derives the empty clause. -/
theorem not_satisfiable_iff_derivable_empty : ¬ Satisfiable S ↔ Derivable S ∅ := by
  refine ⟨fun h ↦ ?_, not_satisfiable_of_derivable_empty⟩
  simpa using exists_derivable_subset_of_entails
    (not_satisfiable_iff_entails_empty.1 h) Clause.not_isTautology_empty

/-- A refutation survives deletion of a clause properly containing another premise. -/
theorem Derivable.empty_sdiff_singleton_of_ssubset (h : Derivable S ∅) (hD : D ∈ S)
    (hDC : D ⊂ C) : Derivable (S \ {C}) ∅ := by
  suffices ∀ E ∈ S, ∃ A ∈ S \ {C}, A ⊆ E by
    simpa using h.exists_derivable_subset this
  intro E hE
  by_cases he : E = C
  · subst E
    exact ⟨D, ⟨hD, ne_of_lt hDC⟩, hDC.1⟩
  · exact ⟨E, ⟨hE, he⟩, Finset.Subset.refl _⟩

end TauCeti.Propositional
