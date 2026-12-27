/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Horn
public import TauCeti.Logic.Propositional.Renaming
public import TauCeti.Logic.Propositional.TwoSat

import TauCeti.Logic.Propositional.Propagation.Resolution

/-!
# Renamable Horn clause sets

A literal is positive after renaming exactly when the renaming assignment falsifies it.
For the renamed clause to be Horn, no two distinct literals of the original clause may
both be false. Lewis's criterion identifies the admissible renamings with the models of
all the two-element subclauses.

We state the criterion for each assignment. Applying the 2-SAT criterion of Aspvall,
Plass and Tarjan in `satisfiable_iff_not_reflTransGen_implies` then characterizes existence
by implication chains. This works even for infinite clause sets, without enumerating the
variables or constructing a finite implication graph.

For unit refutation we work on the original clauses. If there is no unit refutation,
we get a model by starting with the renaming assignment and flipping each variable whose
opposite sign propagates. The pair condition gives completeness directly via
`unitDerivable_empty_iff_exists_forall_propagated_negate`.

## References

* H. R. Lewis, *Renaming a set of clauses as a Horn set*, J. ACM **25** (1978),
  134–135. The renaming criterion is due to Lewis.
* B. Aspvall, M. F. Plass and R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified Boolean formulas*, Inform. Process. Lett. **8** (1979), 121–123.
-/

public section

namespace TauCeti.Propositional

open Relation

variable {V : Type*} {S : Set (Clause V)} {C D : Clause V} {τ : V → Bool}

/-- A clause set is renamable Horn if one choice of polarities makes every clause Horn. -/
def IsRenamableHorn (S : Set (Clause V)) : Prop :=
  ∃ τ, ∀ C ∈ S, (C.rename τ).IsHorn

/-- A single assignment witnesses Hornness after renaming throughout the set. -/
theorem isRenamableHorn_iff :
    IsRenamableHorn S ↔ ∃ τ, ∀ C ∈ S, (C.rename τ).IsHorn := Iff.rfl

/-- If every clause of a set is Horn, the set is renamable Horn. -/
theorem isRenamableHorn_of_forall_isHorn (h : ∀ C ∈ S, C.IsHorn) : IsRenamableHorn S :=
  isRenamableHorn_iff.mpr ⟨fun _ ↦ false, by simpa only [Clause.rename_false] using h⟩

/-- A renaming that works for a set of clauses works for every subset. -/
theorem IsRenamableHorn.mono {T : Set (Clause V)} (h : IsRenamableHorn S) (hTS : T ⊆ S) :
    IsRenamableHorn T := by
  obtain ⟨τ, hτ⟩ := isRenamableHorn_iff.mp h
  exact isRenamableHorn_iff.mpr ⟨τ, fun C hC ↦ hτ C (hTS hC)⟩

/-- The two-element subclauses of the clauses in `S`. Even a complementary pair counts,
while a unit clause contributes no pair. -/
def twoSubclauses (S : Set (Clause V)) : Set (Clause V) :=
  {D | D.card = 2 ∧ ∃ C ∈ S, D ⊆ C}

/-- A two-element subclause must lie entirely in one input clause. -/
theorem mem_twoSubclauses_iff :
    D ∈ twoSubclauses S ↔ D.card = 2 ∧ ∃ C ∈ S, D ⊆ C := Iff.rfl

/-- If `S ⊆ T`, every two-element subclause of a clause in `S` is one of a clause in `T`. -/
theorem twoSubclauses_mono {T : Set (Clause V)} (h : S ⊆ T) :
    twoSubclauses S ⊆ twoSubclauses T := by
  intro D hD
  obtain ⟨hcard, C, hC, hDC⟩ := mem_twoSubclauses_iff.mp hD
  exact mem_twoSubclauses_iff.mpr ⟨hcard, C, h hC, hDC⟩

/-- An empty input supplies no pairs. -/
@[simp]
theorem twoSubclauses_empty : twoSubclauses (∅ : Set (Clause V)) = ∅ := by
  ext
  simp [mem_twoSubclauses_iff]

/-- The set of pair constraints never contains the empty clause. -/
@[simp]
theorem empty_notMem_twoSubclauses : ∅ ∉ twoSubclauses S := by
  simp [mem_twoSubclauses_iff]

/-- Two copies of the same literal give a unit clause and impose no pair constraint. -/
@[simp]
theorem singleton_notMem_twoSubclauses {l : Literal V} :
    ({l} : Clause V) ∉ twoSubclauses S := by
  simp [mem_twoSubclauses_iff]

/-- A pair is a two-element subclause exactly when its literals are distinct and
occur together. -/
@[simp]
theorem pair_mem_twoSubclauses [DecidableEq V] {l k : Literal V} :
    ({l, k} : Clause V) ∈ twoSubclauses S ↔ l ≠ k ∧ ∃ C ∈ S, l ∈ C ∧ k ∈ C := by
  simp [mem_twoSubclauses_iff, Finset.card_pair_eq_two_iff, Finset.insert_subset_iff]

/-- The pair constraints are precisely the pairs of distinct literals from one clause. -/
theorem twoSubclauses_eq_setOf_pair [DecidableEq V] :
    twoSubclauses S = {D | ∃ C ∈ S, ∃ l ∈ C, ∃ k ∈ C, l ≠ k ∧ D = {l, k}} := by
  ext D
  rw [Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨hcard, C, hC, hsub⟩ := mem_twoSubclauses_iff.mp h
    obtain ⟨l, k, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨C, hC, l, hsub (by simp), k, hsub (by simp), hne, rfl⟩
  · rintro ⟨C, hC, l, hl, k, hk, hne, rfl⟩
    exact pair_mem_twoSubclauses.mpr ⟨hne, C, hC, hl, hk⟩

/-- A renaming makes a clause Horn exactly when the assignment satisfies at least one
literal in each pair of distinct literals of the clause. -/
theorem Clause.isHorn_rename_iff :
    (C.rename τ).IsHorn ↔
      ∀ l ∈ C, ∀ k ∈ C, l ≠ k → τ l.1 = l.2 ∨ τ k.1 = k.2 := by
  rw [Clause.isHorn_iff]
  simp only [Clause.mem_rename, Literal.rename_mk, Bool.true_xor]
  constructor
  · rintro h ⟨v, b⟩ hl ⟨w, c⟩ hk hne
    by_contra! hf
    simp only [← Bool.not_eq_iff] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact hne (congrArg (fun x ↦ (x, !τ x)) (h hl hk))
  · intro h v w hv hw
    by_contra hne
    simpa using h _ hv _ hw (fun he ↦ hne (congrArg Prod.fst he))

/-- **Lewis's criterion**, with the renaming specified. The masks producing only Horn
clauses are exactly the models of the two-element subclauses. -/
theorem forall_isHorn_rename_iff (S : Set (Clause V)) (τ : V → Bool) :
    (∀ C ∈ S, (C.rename τ).IsHorn) ↔ Models τ (twoSubclauses S) := by
  classical
  simp only [Clause.isHorn_rename_iff, models_iff, twoSubclauses_eq_setOf_pair, Set.mem_ofPred_eq]
  constructor
  · rintro h _ ⟨C, hC, l, hl, k, hk, hne, rfl⟩
    simpa only [satisfies_insert, satisfies_singleton] using h C hC l hl k hk hne
  · intro h C hC l hl k hk hne
    simpa only [satisfies_insert, satisfies_singleton] using
      h _ ⟨C, hC, l, hl, k, hk, hne, rfl⟩

/-- A clause set admits a Horn renaming exactly when its two-element subclauses
are jointly satisfiable. -/
theorem isRenamableHorn_iff_satisfiable_twoSubclauses :
    IsRenamableHorn S ↔ Satisfiable (twoSubclauses S) := by
  simp only [isRenamableHorn_iff, satisfiable_iff, forall_isHorn_rename_iff]

/-- The empty set of clauses is renamable Horn. -/
@[simp]
theorem isRenamableHorn_empty : IsRenamableHorn (∅ : Set (Clause V)) := by
  simp [isRenamableHorn_iff_satisfiable_twoSubclauses]

variable [DecidableEq V]

/-- A Horn renaming exists exactly when no literal and its negation imply one another
along chains in the two-element subclauses. -/
theorem isRenamableHorn_iff_not_reflTransGen_implies :
    IsRenamableHorn S ↔ ∀ l : Literal V,
      ¬ (ReflTransGen (Implies (twoSubclauses S)) l l.negate ∧
        ReflTransGen (Implies (twoSubclauses S)) l.negate l) := by
  rw [isRenamableHorn_iff_satisfiable_twoSubclauses,
    satisfiable_iff_not_reflTransGen_implies _ fun _ h ↦ (mem_twoSubclauses_iff.mp h).1.le,
    and_iff_right empty_notMem_twoSubclauses]

/-- Unit resolution refutes every unsatisfiable renamable Horn set, finite or infinite. -/
theorem IsRenamableHorn.not_satisfiable_iff_unitDerivable_empty (h : IsRenamableHorn S) :
    ¬Satisfiable S ↔ UnitDerivable S ∅ := by
  classical
  refine ⟨fun hS ↦ ?_, fun hd ↦ not_satisfiable_of_derivable_empty hd.derivable⟩
  obtain ⟨τ, hτ⟩ := isRenamableHorn_iff.mp h
  let σ := fun v ↦ if Propagated S ∅ (v, !τ v) then !τ v else τ v
  have hσ : ¬Models σ S := fun hm ↦ hS hm.satisfiable
  simp only [models_iff, satisfies_iff] at hσ
  push Not at hσ
  obtain ⟨C, hC, hf⟩ := hσ
  -- In a falsified clause the sign opposite the default propagates exactly
  -- at those variables whose literal was true by default.
  have hflip (k : Literal V) (hk : k ∈ C) :
      Propagated S ∅ (k.1, !τ k.1) ↔ τ k.1 = k.2 := by
    have hne := hf k hk
    simp only [σ] at hne
    split at hne <;> grind
  have hp (k : Literal V) (hk : k ∈ C) (he : τ k.1 = k.2) : Propagated S ∅ k.negate := by
    obtain ⟨v, b⟩ := k
    simpa only [he, Literal.negate_mk] using (hflip _ hk).mpr he
  refine unitDerivable_empty_iff_exists_forall_propagated_negate.mpr ⟨C, hC, ?_⟩
  rintro ⟨v, b⟩ hl
  by_cases he : τ v = b
  · exact hp _ hl he
  -- If the default falsified this literal, it satisfied every other one.
  exfalso
  apply he ((hflip _ hl).mp ?_)
  rw [← Bool.eq_not_of_ne (Ne.symm he)]
  refine .unit hC hl fun k hk hne ↦ hp k hk ?_
  exact (Clause.isHorn_rename_iff.mp (hτ C hC) _ hl k hk hne.symm).resolve_left he

end TauCeti.Propositional
