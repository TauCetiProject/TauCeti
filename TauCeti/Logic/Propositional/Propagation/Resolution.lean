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

Unit resolution on `S` augmented by singleton clauses from `M` derives exactly the clauses
obtained from a clause in `S` or a singleton from `M` by deleting zero or more literals
whose negations propagate from `S` and `M`.
-/

public section

open Std.Internal.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V] {S : Set (Clause V)} {M : Set (Literal V)}
  {l : Literal V} {C : Clause V}

/-- A propagated literal has a unit derivation from the input clauses and initial units. -/
theorem Propagated.unitDerivable (h : Propagated S M l) :
    UnitDerivable (S ∪ (fun k ↦ ({k} : Clause V)) '' M) {l} := by
  refine Set.mem_ofPred_eq.mp (h.mem_of_isPropagationClosed
    (N := {k | UnitDerivable (S ∪ (fun j ↦ ({j} : Clause V)) '' M) {k}}) ?_ ?_)
  · intro k hk
    rw [Set.mem_ofPred_eq]
    exact UnitDerivable.of_mem (Set.mem_union_right _ (Set.mem_image_of_mem _ hk))
  · apply isPropagationClosed_iff.mpr
    intro D hD k hk ih
    simp only [Set.mem_ofPred_eq] at ih ⊢
    rw [← Finset.sdiff_erase_self hk]
    refine UnitDerivable.sdiff (.of_mem (Set.mem_union_left _ hD)) ?_
    exact fun j hj hj' ↦ ih j hj (Finset.mem_erase.mp hj').1

omit [DecidableEq V] in
private theorem propagated_of_unit_subset {D : Clause V}
    (hD : D ∈ S ∪ (fun k ↦ ({k} : Clause V)) '' M) (hl : l ∈ D)
    (hp : ∀ k ∈ D, k ∉ ({l} : Clause V) → Propagated S M k.negate) :
    Propagated S M l := by
  simp only [Set.mem_union, Set.mem_image] at hD
  rcases hD with hD | ⟨k, hk, rfl⟩
  · exact .unit hD hl fun k h hne ↦ hp k h (by simpa using hne)
  · obtain rfl := Finset.mem_singleton.mp hl
    exact .of_mem hk

/-- Unit resolution on `S` augmented by the singleton clauses from `M` derives `C` exactly
when `C` comes from a clause in `S` or a singleton from `M` by deleting zero or more literals
whose negations propagate from `S` and `M`.

For `C = ∅`, simplification gives the refutation criterion for this augmented input:
every literal of some clause in `S` or singleton from `M` has a propagated negation. -/
theorem unitDerivable_iff_exists_subset_and_propagated_negate_of_notMem :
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

/-- A literal `l` propagates from `S` and `M` exactly when `{l}` is unit derivable from
`S` augmented by the singleton clauses from `M`. Simplification applies this in reverse
before the image of an empty or singleton assumption set simplifies away. -/
@[simp↓ ←]
theorem propagated_iff_unitDerivable :
    Propagated S M l ↔ UnitDerivable (S ∪ (fun k ↦ ({k} : Clause V)) '' M) {l} := by
  refine ⟨Propagated.unitDerivable, fun h ↦ ?_⟩
  obtain ⟨D, hD, hs, hp⟩ := unitDerivable_iff_exists_subset_and_propagated_negate_of_notMem.mp h
  exact propagated_of_unit_subset hD (hs (Finset.mem_singleton_self _)) hp

/-- Without initial assumptions, unit resolution refutes `S` exactly when the negations of
all literals of some clause in `S` propagate from the empty set. -/
theorem unitDerivable_empty_iff_exists_forall_propagated_negate :
    UnitDerivable S ∅ ↔ ∃ D ∈ S, ∀ k ∈ D, Propagated S ∅ k.negate := by
  simpa using unitDerivable_iff_exists_subset_and_propagated_negate_of_notMem
    (S := S) (M := ∅) (C := ∅)

end TauCeti.Propositional
