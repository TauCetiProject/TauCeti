/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Propositional.Propagation.Basic
public import TauCeti.Logic.Propositional.UnitResolution

/-!
# Unit propagation and unit derivations

A unit derivation starts at an input clause and deletes literals whose negations have been
propagated. This also characterizes the empty clause, including when it is itself an input.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {S : Set (Clause V)} {M : Set (Literal V)}
  {l : Literal V} {C : Clause V}

/-- A propagated literal has a unit derivation from the input clauses and initial units. -/
theorem Propagated.unitDerivable (h : Propagated S M l) :
    UnitDerivable (S ∪ (fun k ↦ ({k} : Clause V)) '' M) {l} := by
  induction h with
  | of_mem hl => exact .of_mem (.inr ⟨_, hl, rfl⟩)
  | @unit D k hD hk _ ih =>
    rw [← Finset.sdiff_erase_self hk]
    refine UnitDerivable.sdiff (.of_mem (.inl hD)) ?_
    exact fun j hj hj' ↦ ih j hj (Finset.mem_erase.mp hj').1

omit [DecidableEq V] in
private theorem propagated_of_unit_subset {D : Clause V}
    (hD : D ∈ S ∪ (fun k ↦ ({k} : Clause V)) '' M) (hl : l ∈ D)
    (hp : ∀ k ∈ D, k ∉ ({l} : Clause V) → Propagated S M k.negate) :
    Propagated S M l := by
  rcases hD with hD | ⟨k, hk, rfl⟩
  · exact .unit hD hl fun k h hne ↦ hp k h (by simpa using hne)
  · obtain rfl := Finset.mem_singleton.mp hl
    exact .of_mem hk

/-- A clause is unit derivable exactly when it is an input clause with some
literals deleted, each of whose negations can be propagated. -/
theorem unitDerivable_iff_exists_subset_propagated :
    UnitDerivable (S ∪ (fun k ↦ ({k} : Clause V)) '' M) C ↔
      ∃ D ∈ S ∪ (fun k ↦ ({k} : Clause V)) '' M, C ⊆ D ∧
        ∀ k ∈ D, k ∉ C → Propagated S M k.negate := by
  constructor
  · intro h
    induction h with
    | of_mem hC => exact ⟨_, hC, Finset.Subset.refl _, fun _ hk hn ↦ (hn hk).elim⟩
    | @unit E l _ _ _ ihl ihE =>
      obtain ⟨R, hR, hlR, hpR⟩ := ihl
      obtain ⟨D, hD, hED, hpD⟩ := ihE
      have hl := propagated_of_unit_subset hR (hlR (Finset.mem_singleton_self _)) hpR
      refine ⟨D, hD, (Finset.erase_subset _ _).trans hED, ?_⟩
      intro k hk hn
      by_cases he : k = l.negate
      · simpa [he] using hl
      · exact hpD k hk fun h ↦ hn (Finset.mem_erase.mpr ⟨he, h⟩)
  · rintro ⟨D, hD, hCD, hp⟩
    rw [← Finset.sdiff_sdiff_eq_self hCD]
    exact (UnitDerivable.of_mem hD).sdiff fun k hk hd ↦
      (hp k hk (Finset.mem_sdiff.mp hd).2).unitDerivable

/-- Propagated literals are precisely the unit clauses obtainable by unit resolution. -/
theorem propagated_iff_unitDerivable :
    Propagated S M l ↔ UnitDerivable (S ∪ (fun k ↦ ({k} : Clause V)) '' M) {l} := by
  refine ⟨Propagated.unitDerivable, fun h ↦ ?_⟩
  obtain ⟨D, hD, hs, hp⟩ := unitDerivable_iff_exists_subset_propagated.mp h
  exact propagated_of_unit_subset hD (hs (Finset.mem_singleton_self _)) hp

/-- A unit refutation exists exactly when all literals of some input clause,
possibly an initial unit, have propagated negations. -/
theorem unitDerivable_empty_iff_exists_forall_propagated :
    UnitDerivable (S ∪ (fun k ↦ ({k} : Clause V)) '' M) ∅ ↔
      ∃ D ∈ S ∪ (fun k ↦ ({k} : Clause V)) '' M, ∀ k ∈ D, Propagated S M k.negate := by
  simp [unitDerivable_iff_exists_subset_propagated]

end TauCeti.Propositional
