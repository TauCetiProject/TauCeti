/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Clause.Basic
public import Mathlib.Topology.Constructions

import Mathlib.Topology.Compactness.Compact

/-!
# Compactness of propositional clause sets

The assignments of an arbitrary variable type form the compact product space `V → Bool`.
Satisfying a clause is a closed condition: it is a finite union of conditions on individual
coordinates. Consequently a clause set has a model if every finite subset has a model.
Mathlib's `Function.compactSpace` supplies product compactness, and
`CompactSpace.iInter_nonempty` turns the finite intersection property of the closed clause
conditions into a common satisfying assignment.

The finite-witness forms for unsatisfiability and entailment allow arguments about arbitrary
clause sets to reduce to finite premises. In particular, finite resolution completeness can
be extended to infinite clause sets using a finite unsatisfiable subset.

## Main results

* `TauCeti.Propositional.satisfiable_iff_forall_finset`: compactness for clause sets, without
  any finiteness or decidable-equality assumption on the variable type.
* `TauCeti.Propositional.not_satisfiable_iff_exists_finset`: an unsatisfiable clause set has
  a finite unsatisfiable subset.
* `TauCeti.Propositional.entails_iff_exists_finset`: entailment of a clause has finite premises.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} {S : Set (Clause V)} {C : Clause V}

/-- The assignments satisfying a clause form a closed subset of the product of the discrete
spaces of Boolean values. -/
theorem isClosed_setOfPred_satisfies (C : Clause V) : IsClosed {τ : V → Bool | Satisfies τ C} := by
  have hset : {τ : V → Bool | Satisfies τ C} =
      ⋃ l ∈ C, {τ : V → Bool | τ l.1 = l.2} := by
    ext τ
    simp [satisfies_iff]
  rw [hset]
  refine isClosed_biUnion_finset fun l _ ↦ ?_
  simpa only [Set.preimage_singleton] using
    IsClosed.preimage (continuous_apply (A := fun _ : V ↦ Bool) l.1)
      (isClosed_discrete ({l.2} : Set Bool))

/-- The models of any clause set form a closed subset of the assignment space. -/
theorem isClosed_setOfPred_models (S : Set (Clause V)) : IsClosed {τ : V → Bool | Models τ S} := by
  have hset : {τ : V → Bool | Models τ S} = ⋂ C ∈ S, {τ | Satisfies τ C} := by
    ext τ
    simp [models_iff]
  rw [hset]
  exact isClosed_biInter fun C _ ↦ isClosed_setOfPred_satisfies C

/-- **Propositional compactness**: a clause set is satisfiable if and only if every finite
subset is satisfiable. This holds for every variable type, including the empty type. -/
theorem satisfiable_iff_forall_finset :
    Satisfiable S ↔ ∀ F : CNF V, (F : Set (Clause V)) ⊆ S → Satisfiable (F : Set (Clause V)) := by
  classical
  refine ⟨fun h _ hF ↦ h.mono hF, fun h ↦ ?_⟩
  have hclosed : ∀ C : S, IsClosed {τ : V → Bool | Satisfies τ C.val} :=
    fun C ↦ isClosed_setOfPred_satisfies C.val
  have hfinite : ∀ s : Finset S, (⋂ C ∈ s, {τ : V → Bool | Satisfies τ C.val}).Nonempty := by
    intro s
    obtain ⟨τ, hτ⟩ := satisfiable_iff.1
      (h (s.map (Function.Embedding.subtype (· ∈ S))) s.map_subtype_subset)
    refine ⟨τ, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro C hC
    exact hτ.satisfies (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hC))
  obtain ⟨τ, hτ⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine satisfiable_iff.2 ⟨τ, models_iff.2 (fun C hC ↦ ?_)⟩
  exact Set.mem_iInter.1 hτ ⟨C, hC⟩

/-- An unsatisfiable clause set has a finite unsatisfiable subset. -/
theorem not_satisfiable_iff_exists_finset :
    ¬Satisfiable S ↔ ∃ F : CNF V, (F : Set (Clause V)) ⊆ S ∧ ¬Satisfiable (F : Set (Clause V)) := by
  rw [satisfiable_iff_forall_finset]
  push Not
  rfl

/-- Entailment of a clause from an arbitrary clause set uses only finitely many premises. -/
theorem entails_iff_exists_finset :
    Entails S C ↔ ∃ F : CNF V, (F : Set (Clause V)) ⊆ S ∧ Entails (F : Set (Clause V)) C := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨F, hFS, hF⟩ ↦ hF.mono_left hFS⟩
  obtain ⟨F, hF, hunsat⟩ := not_satisfiable_iff_exists_finset.1
    (entails_iff_not_satisfiable_union.1 h)
  refine ⟨F.filter (· ∈ S), ?_, entails_iff_not_satisfiable_union.2 ?_⟩
  · simp only [Finset.coe_filter, ← Finset.mem_coe, ← Set.inter_ofPred_eq_sep]
    exact Set.inter_subset_right
  · intro hsat
    apply hunsat
    apply hsat.mono
    simp only [Finset.coe_filter, ← Finset.mem_coe, ← Set.inter_ofPred_eq_sep,
      Set.inter_union_distrib_right]
    exact Set.subset_inter Set.subset_union_left hF

end TauCeti.Propositional
