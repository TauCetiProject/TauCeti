/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Propositional.ReverseUnitPropagation
public import TauCeti.Logic.Propositional.Blocked

/-!
# Resolution asymmetric tautologies

A clause `C` is a resolution asymmetric tautology (RAT) on pivot `l` relative to `S` if
`l ∈ C` and `C ∪ D.erase l.negate` passes reverse unit propagation (RUP) with respect
to `S` for each `D ∈ S` containing `l.negate`. The entire candidate clause is retained.
Adding a RAT clause preserves satisfiability, although a model may need to change
the value of its pivot variable.

## References

* M. Järvisalo, M. J. H. Heule and A. Biere, *Inprocessing Rules*, IJCAR 2012,
  Definition 3 and Proposition 1.
* N. Wetzler, M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim: Efficient Checking
  and Trimming Using Expressive Clausal Proofs*, SAT 2014, Section 2.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-- The RAT test requires `l ∈ C` and reverse unit propagation of `C ∪ D.erase l.negate`
with respect to `S` for every `D ∈ S` containing `l.negate`. -/
def IsRAT (S : Set (Clause V)) (C : Clause V) (l : Literal V) : Prop :=
  l ∈ C ∧ ∀ D ∈ S, l.negate ∈ D → IsRUP S (C ∪ D.erase l.negate)

variable {S : Set (Clause V)} {C D : Clause V} {l : Literal V}

/-- The RAT test checks the pivot and all asymmetric resolvents. -/
theorem isRAT_iff : IsRAT S C l ↔
    l ∈ C ∧ ∀ D ∈ S, l.negate ∈ D → IsRUP S (C ∪ D.erase l.negate) := Iff.rfl

/-- Pivot membership and reverse unit propagation for each asymmetric resolvent suffice. -/
theorem IsRAT.mk (hl : l ∈ C)
    (h : ∀ D ∈ S, l.negate ∈ D → IsRUP S (C ∪ D.erase l.negate)) : IsRAT S C l :=
  isRAT_iff.mpr ⟨hl, h⟩

/-- The pivot belongs to the candidate clause. -/
@[grind →] theorem IsRAT.mem (h : IsRAT S C l) : l ∈ C := (isRAT_iff.mp h).1

/-- For an empty source the sole requirement is pivot membership. -/
@[simp] theorem isRAT_empty : IsRAT ∅ C l ↔ l ∈ C := by
  simp [IsRAT]

/-- The empty clause has no RAT pivot. -/
@[simp] theorem not_isRAT_empty : ¬ IsRAT S ∅ l := by
  simp [IsRAT]

/-- Every asymmetric resolvent passes reverse unit propagation. If the opposite pivot
is absent, the resolvent already contains the entire input clause. -/
theorem IsRAT.isRUP_union_erase (h : IsRAT S C l) (hD : D ∈ S) :
    IsRUP S (C ∪ D.erase l.negate) := by
  by_cases hn : l.negate ∈ D
  · exact (isRAT_iff.mp h).2 D hD hn
  · rw [Finset.erase_eq_of_notMem hn]
    exact isRUP_of_subset hD Finset.subset_union_right

/-- Enlarging the candidate retains the RAT property at the same pivot. -/
theorem IsRAT.mono_right (h : IsRAT S C l) (hCD : C ⊆ D) : IsRAT S D l :=
  IsRAT.mk (hCD h.mem) fun _ hE _ ↦
    (h.isRUP_union_erase hE).mono_right (Finset.union_subset_union_left hCD)

/-- A reverse unit propagation clause is RAT on every one of its literals. -/
theorem IsRUP.isRAT (h : IsRUP S C) (hl : l ∈ C) : IsRAT S C l :=
  IsRAT.mk hl fun _ _ _ ↦ h.mono_right Finset.subset_union_left

/-- Every blocked clause is RAT on its blocking literal. -/
theorem Clause.IsBlocked.isRAT (h : C.IsBlocked S l) : IsRAT S C l :=
  IsRAT.mk h.mem fun _ hD hn ↦ (h.isTautology_union_erase hD hn).isRUP

/-- The source `S` entails `C ∪ D.erase l.negate` for every `D ∈ S`, including clauses
that do not contain `l.negate`. -/
theorem IsRAT.entails_union_erase (h : IsRAT S C l) (hD : D ∈ S) :
    Entails S (C ∪ D.erase l.negate) :=
  (h.isRUP_union_erase hD).entails

/-- Adding a RAT clause preserves satisfiability. -/
theorem IsRAT.satisfiable_insert_iff (h : IsRAT S C l) :
    Satisfiable (insert C S) ↔ Satisfiable S :=
  satisfiable_insert_iff_of_entails_union_erase h.mem (fun _ hD _ ↦ h.entails_union_erase hD)

end TauCeti.Propositional
