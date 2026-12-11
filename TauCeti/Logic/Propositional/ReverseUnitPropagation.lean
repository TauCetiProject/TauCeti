/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.UnitResolution

/-!
# Reverse unit propagation

A clause has the reverse unit propagation property when adding the unit negation of each
of its literals permits a unit-resolution refutation. Such a clause is entailed by the input
clause set. Adding input clauses or adding literals to the tested clause preserves the property.

## References

* N. Wetzler, M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim: efficient checking and trimming
  using expressive clausal proofs*, SAT 2014, Section 2.
* M. Järvisalo, M. J. H. Heule and A. Biere, *Inprocessing rules*, IJCAR 2012, Section 3.1.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-- The reverse unit propagation property: the empty clause is unit derivable after adding
the unit clauses negating the literals of `C` to `S`. -/
def IsRUP (S : Set (Clause V)) (C : Clause V) : Prop :=
  UnitDerivable (S ∪ (fun l ↦ ({l.negate} : Clause V)) '' (C : Set (Literal V))) ∅

/-- Reverse unit propagation is unit refutation after adjoining the negated literals. -/
theorem isRUP_def (S : Set (Clause V)) (C : Clause V) :
    IsRUP S C ↔
      UnitDerivable (S ∪ (fun l ↦ ({l.negate} : Clause V)) '' (C : Set (Literal V))) ∅ := by
  rfl

variable {S T : Set (Clause V)} {C D : Clause V}

/-- A clause with the reverse unit propagation property is entailed by its input clause set. -/
theorem IsRUP.entails (h : IsRUP S C) : Entails S C :=
  entails_iff_not_satisfiable_union.2 (not_satisfiable_of_derivable_empty h.derivable)

/-- Adding input clauses preserves the reverse unit propagation property. -/
theorem IsRUP.mono_left (h : IsRUP S C) (hST : S ⊆ T) : IsRUP T C :=
  h.mono (Set.union_subset_union hST (Set.Subset.refl _))

/-- Adding literals to the tested clause preserves the reverse unit propagation property. -/
theorem IsRUP.mono_right (h : IsRUP S C) (hCD : C ⊆ D) : IsRUP S D := by
  apply h.mono
  exact Set.union_subset_union (Set.Subset.refl _) (Set.image_mono hCD)

end TauCeti.Propositional
