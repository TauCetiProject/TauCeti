/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Clause

/-!
# Blocked clauses

A clause is blocked on one of its literals when every clause containing the opposite literal
gives a tautology after asymmetric resolution. Pure literals and tautological clauses give
blocked clauses, without requiring the source clause set to be finite.

Blocked clauses originate with O. Kullmann (1999). The conjunction extension follows
M. Järvisalo, M. J. H. Heule and A. Biere, *Inprocessing Rules* (2012), Section 7.
The asymmetric resolvent retains the entire candidate clause and removes the opposite pivot
from the clause drawn from the source set, following N. Wetzler,
M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim* (2014), Section 2.
Blocking justifies adding the conjunction-extension clauses in every order.
-/

public section

open Std.Internal.Sat (Literal)

namespace TauCeti.Propositional.Clause

variable {V : Type*} [DecidableEq V]

/-- A clause is blocked on a member literal if every asymmetric resolvent is tautological. -/
def IsBlocked (C : Clause V) (S : Set (Clause V)) (l : Literal V) : Prop :=
  l ∈ C ∧ ∀ D ∈ S, l.negate ∈ D → (C ∪ D.erase l.negate).IsTautology

variable {C : Clause V} {S T : Set (Clause V)} {l : Literal V}

/-- Blocking is pivot membership together with tautology of every asymmetric resolvent. -/
theorem isBlocked_iff : C.IsBlocked S l ↔
    l ∈ C ∧ ∀ D ∈ S, l.negate ∈ D → (C ∪ D.erase l.negate).IsTautology :=
  (Iff.rfl)

/-- Pivot membership and the asymmetric-resolvent obligations give a blocked clause. -/
theorem IsBlocked.mk (hl : l ∈ C)
    (h : ∀ D ∈ S, l.negate ∈ D → (C ∪ D.erase l.negate).IsTautology) :
    C.IsBlocked S l :=
  isBlocked_iff.mpr ⟨hl, h⟩

/-- A blocking pivot belongs to the blocked clause. -/
theorem IsBlocked.mem (h : C.IsBlocked S l) : l ∈ C :=
  (isBlocked_iff.mp h).1

/-- The asymmetric resolvent with a source clause containing the opposite pivot is tautological. -/
theorem IsBlocked.isTautology_union_erase (h : C.IsBlocked S l) {D : Clause V}
    (hD : D ∈ S) (hn : l.negate ∈ D) : (C ∪ D.erase l.negate).IsTautology :=
  (isBlocked_iff.mp h).2 D hD hn

/-- Removing source clauses preserves blocking. -/
theorem IsBlocked.mono (h : C.IsBlocked S l) (hTS : T ⊆ S) : C.IsBlocked T l :=
  ⟨h.1, fun D hD hn => h.2 D (hTS hD) hn⟩

/-- A member literal with no opposite occurrence in the source blocks its clause. -/
theorem isBlocked_of_pure (hl : l ∈ C) (hpure : ∀ D ∈ S, l.negate ∉ D) :
    C.IsBlocked S l :=
  ⟨hl, fun D hD hn => (hpure D hD hn).elim⟩

/-- A tautological clause is blocked on every member literal. -/
theorem isBlocked_of_isTautology (hl : l ∈ C) (hC : C.IsTautology) : C.IsBlocked S l :=
  ⟨hl, fun _ _ _ => hC.mono Finset.subset_union_left⟩

/-- Blocking against the empty source is exactly pivot membership. -/
@[simp] theorem isBlocked_empty : C.IsBlocked ∅ l ↔ l ∈ C := by
  simp [IsBlocked]

/-- Blocking against a singleton requires exactly its asymmetric-resolvent obligation. -/
@[simp] theorem isBlocked_singleton {D : Clause V} :
    C.IsBlocked {D} l ↔ l ∈ C ∧
      (l.negate ∈ D → (C ∪ D.erase l.negate).IsTautology) := by
  simp only [IsBlocked, Set.forall_mem_singleton]

/-- Blocking against a union is blocking against both source sets. -/
@[simp] theorem isBlocked_union : C.IsBlocked (S ∪ T) l ↔
    C.IsBlocked S l ∧ C.IsBlocked T l := by
  simp only [IsBlocked, Set.forall_mem_union]
  grind

/-- Adding a source clause adds exactly its asymmetric-resolvent obligation. -/
@[simp] theorem isBlocked_insert {D : Clause V} :
    C.IsBlocked (insert D S) l ↔ C.IsBlocked S l ∧
      (l.negate ∈ D → (C ∪ D.erase l.negate).IsTautology) := by
  simp only [IsBlocked, Set.forall_mem_insert]
  exact (and_congr_right' and_comm).trans and_assoc.symm

/-- If `x` is absent from the original source and distinct from both input variables, every
conjunction-extension clause is blocked against every subset of the extension clauses.
Thus they may be added in any order, even when the original source is infinite. -/
theorem isBlocked_conjunction_extension {x : V} {a b : Literal V}
    (ha : a.1 ≠ x) (hb : b.1 ≠ x) (hfresh : ∀ D ∈ S, x ∉ D.vars)
    (hT : T ⊆ {({(x, false), a} : Clause V), {(x, false), b},
      {(x, true), a.negate, b.negate}}) :
    ({(x, false), a} : Clause V).IsBlocked (S ∪ T) (x, false) ∧
    ({(x, false), b} : Clause V).IsBlocked (S ∪ T) (x, false) ∧
    ({(x, true), a.negate, b.negate} : Clause V).IsBlocked (S ∪ T) (x, true) := by
  have hpure (c : Bool) : ∀ D ∈ S, (x, c) ∉ D := fun D hD hn =>
    hfresh D hD (mem_vars_of_mem hn)
  have hnot (c : Literal V) (hc : c.1 ≠ x) (v : Bool) : (x, v) ≠ c :=
    fun h => hc (congrArg Prod.fst h.symm)
  have hnegnot (c : Literal V) (hc : c.1 ≠ x) (v : Bool) : (x, v) ≠ c.negate :=
    fun h => hc (by simpa using congrArg Prod.fst h.symm)
  have hresolve (C D : Clause V) (c : Literal V) (hc : c ∈ C)
      (hd : c.negate ∈ D) {l : Literal V} (hne : c.negate ≠ l.negate) :
      (C ∪ D.erase l.negate).IsTautology :=
    isTautology_iff.mpr ⟨c, Finset.mem_union.mpr (Or.inl hc),
      Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne, hd⟩))⟩
  have hnegative (c : Literal V) (hc : c ∈ ({a, b} : Finset (Literal V))) :
      ({(x, false), c} : Clause V).IsBlocked
        (S ∪ {({(x, false), a} : Clause V), {(x, false), b},
          {(x, true), a.negate, b.negate}}) (x, false) := by
    rw [isBlocked_union]
    refine ⟨isBlocked_of_pure (by simp) (by simpa using hpure true), ?_⟩
    simp only [isBlocked_iff, Set.forall_mem_insert, Set.forall_mem_singleton]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp [Literal.negate_mk, hnot a ha true]
    · simp [Literal.negate_mk, hnot b hb true]
    · intro _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hresolve _ _ c (by simp) (by simp)
          (by simpa using (hnegnot c ha true).symm)
      · exact hresolve _ _ c (by simp) (by simp)
          (by simpa using (hnegnot c hb true).symm)
  have hpositive : ({(x, true), a.negate, b.negate} : Clause V).IsBlocked
      (S ∪ {({(x, false), a} : Clause V), {(x, false), b},
        {(x, true), a.negate, b.negate}}) (x, true) := by
    rw [isBlocked_union]
    refine ⟨isBlocked_of_pure (by simp) (by simpa using hpure false), ?_⟩
    simp only [isBlocked_iff, Set.forall_mem_insert, Set.forall_mem_singleton]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro _
      exact hresolve _ _ a.negate (by simp) (by simp)
        (by simpa using (hnot a ha false).symm)
    · intro _
      exact hresolve _ _ b.negate (by simp) (by simp)
        (by simpa using (hnot b hb false).symm)
    · simp [Literal.negate_mk, hnegnot a ha false, hnegnot b hb false]
  exact ⟨(hnegative a (by simp)).mono (Set.union_subset_union_right S hT),
    (hnegative b (by simp)).mono (Set.union_subset_union_right S hT),
    hpositive.mono (Set.union_subset_union_right S hT)⟩

end TauCeti.Propositional.Clause
