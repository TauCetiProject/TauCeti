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
Tautologies and unit-derivable clauses have the property, and input resolution preserves it.
Each member of a resolution derivation has the property with respect to the input clauses
together with the later members of the derivation.

The preservation theorem extends Proposition 3 of Beame, Kautz and Sabharwal (2004)
to input derivations with no distinctness restriction on the resolved variables.

## References

* P. Beame, H. Kautz and A. Sabharwal, *Towards understanding and harnessing the potential of
  clause learning*, J. Artificial Intelligence Res. **22** (2004), 319–351, Proposition 3.
* N. Wetzler, M. J. H. Heule and W. A. Hunt Jr., *DRAT-trim: efficient checking and trimming
  using expressive clausal proofs*, SAT 2014, Section 2.
* M. Järvisalo, M. J. H. Heule and A. Biere, *Inprocessing rules*, IJCAR 2012, Section 3.1.
-/

public section

open Std.Internal.Sat (Literal)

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

/-- Each literal of a candidate clause contributes a negated unit to its RUP test. -/
theorem unitDerivable_negate_of_mem {k : Literal V} (hk : k ∈ C) :
    UnitDerivable (S ∪ (fun l ↦ ({l.negate} : Clause V)) '' (C : Set (Literal V))) {k.negate} :=
  .of_mem (.inr ⟨k, hk, rfl⟩)

/-- Any unit-derivable clause passes the reverse unit propagation test. -/
theorem UnitDerivable.isRUP (h : UnitDerivable S C) : IsRUP S C := by
  rw [isRUP_def, ← Finset.sdiff_self C]
  exact (h.mono Set.subset_union_left).sdiff fun _ hl _ ↦ unitDerivable_negate_of_mem hl

/-- A clause subsumed by an input clause passes reverse unit propagation. -/
theorem isRUP_of_subset (hC : C ∈ S) (hCD : C ⊆ D) : IsRUP S D :=
  (UnitDerivable.of_mem hC).isRUP.mono_right hCD

/-- Every tautology passes the reverse unit propagation test for any input clause set. -/
theorem Clause.IsTautology.isRUP (hC : C.IsTautology) : IsRUP S C := by
  obtain ⟨l, hl, hn⟩ := Clause.isTautology_iff.mp hC
  rw [isRUP_def]
  simpa using (unitDerivable_negate_of_mem (S := S) hl).unit
    (unitDerivable_negate_of_mem hn) (Finset.mem_singleton_self _)

/-- Resolving a unit-derivable clause with a reverse unit propagation clause preserves
reverse unit propagation. Neither clause needs to contain its pivot literal. -/
theorem IsRUP.resolve (hD : IsRUP S D) (hC : UnitDerivable S C) (l : Literal V) :
    IsRUP S (Propositional.resolve C D l) := by
  by_cases hl : l ∈ C
  · refine UnitDerivable.trans hD ?_
    rintro E (hE | ⟨k, hk, rfl⟩)
    · exact .of_mem (.inl hE)
    dsimp only
    by_cases he : k = l.negate
    · rw [he, Literal.negate_negate, ← Finset.sdiff_erase_self hl]
      exact (hC.mono Set.subset_union_left).sdiff fun a _ ha ↦
        unitDerivable_negate_of_mem (mem_resolve.mpr (.inl (Finset.mem_erase.mp ha)))
    · exact unitDerivable_negate_of_mem (mem_resolve.mpr (.inr ⟨he, hk⟩))
  · exact hC.isRUP.mono_right (subset_resolve_of_subset_left (Finset.Subset.refl _) hl)

/-- Every clause input-derivable from a reverse unit propagation clause over `S` has
the reverse unit propagation property over `S` (cf. Beame, Kautz and Sabharwal, Proposition 3). -/
theorem InputDerivable.isRUP {E : Clause V} (h : InputDerivable S D E) (hD : IsRUP S D) :
    IsRUP S E := by
  induction h with
  | refl => exact hD
  | resolve _ hR _ _ ih => exact ih.resolve (.of_mem hR) _

/-- A member `C` of a resolution derivation from `S` has the reverse unit propagation property
with respect to `S` together with the members that come after `C` in the list. -/
theorem IsDerivation.isRUP {L₁ L₂ : List (Clause V)}
    (h : IsDerivation S (L₁ ++ C :: L₂)) : IsRUP (S ∪ {E | E ∈ L₂}) C := by
  induction L₁ with
  | nil =>
    rw [List.nil_append] at h
    obtain ⟨hC | ⟨A, hA, B, hB, l, -, -, rfl⟩, -⟩ := isDerivation_cons_iff.1 h
    · exact isRUP_of_subset (.inl hC) subset_rfl
    · exact (isRUP_of_subset (Set.mem_union_right S hB) subset_rfl).resolve
        (.of_mem (Set.mem_union_right S hA)) l
  | cons A L₁ ih =>
    rw [List.cons_append] at h
    exact ih h.of_cons

end TauCeti.Propositional
