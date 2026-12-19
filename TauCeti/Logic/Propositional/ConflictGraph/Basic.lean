/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.ConflictGraph.Literal

/-!
# Satisfiability as an independent set of literal occurrences

A model of a CNF `F` selects one true literal from each clause. Conversely, an independent set
of occurrences of `F` with `F.card` vertices contains exactly one occurrence of each clause.
Its literals are consistent, so one assignment makes all of them true and hence models `F`.

## References

* R. M. Karp, *Reducibility Among Combinatorial Problems* (1972), pp. 97–98. The conflict
  graph on the occurrences of a formula is the complement of his SAT-to-CLIQUE graph.
* Dominik Peters, *HardnessReductionsLean*, `HardnessReductions/Graph/Clique/FromSat.lean`.
  His `assignmentOfOccs` and `satisfiable_iff_exists_clique` formalize the corresponding
  assignment construction and equivalence for cliques of literal occurrences.
-/

public section

open Std.Internal.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*}

/-- Two clause-literal pairs are adjacent exactly when they are distinct and either
their clauses agree or their literals are complementary. -/
abbrev conflictGraph (V : Type*) : SimpleGraph (Clause V × Literal V) :=
  literalConflictGraph Prod.fst Prod.snd

/-- An independent set of pairs whose clauses belong to `F` has at most `F.card` elements. -/
theorem card_le_card_of_isIndepSet_conflictGraph {F : CNF V} {s : Finset (Clause V × Literal V)}
    (hF : Set.MapsTo Prod.fst (s : Set (Clause V × Literal V)) F)
    (hs : (conflictGraph V).IsIndepSet (s : Set _)) :
    s.card ≤ F.card :=
  Finset.card_le_card_of_injOn Prod.fst hF (injOn_tag_of_isIndepSet_literalConflictGraph hs)

/-- Projecting an independent set of `F.card` pairs with clauses in `F` onto their clauses
gives a bijection with `F`. -/
theorem bijOn_fst_of_isNIndepSet_conflictGraph {F : CNF V} {s : Finset (Clause V × Literal V)}
    (hF : Set.MapsTo Prod.fst (s : Set (Clause V × Literal V)) F)
    (hs : (conflictGraph V).IsNIndepSet F.card s) :
    Set.BijOn Prod.fst (s : Set (Clause V × Literal V)) F := by
  have hinj := injOn_tag_of_isIndepSet_literalConflictGraph hs.isIndepSet
  exact ⟨hF, hinj, Finset.surjOn_of_injOn_of_card_le Prod.fst hF hinj hs.card_eq.ge⟩

/-- A CNF is satisfiable exactly when it has an independent set of occurrences whose cardinality
is the number of clauses. -/
theorem satisfiable_iff_exists_isNIndepSet (F : CNF V) :
    Satisfiable (F : Set (Clause V)) ↔ ∃ s ⊆ F.occurrences,
      (conflictGraph V).IsNIndepSet F.card s := by
  rw [satisfiable_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    choose pick hmem htrue using fun C : F ↦ satisfies_iff.mp (hτ.satisfies C.property)
    let vertex (C : F) := (C.val, pick C)
    have htags : Function.Injective (Prod.fst ∘ vertex) := Subtype.val_injective
    refine ⟨F.attach.map ⟨vertex, htags.of_comp⟩, ?_, ?_, by simp⟩
    · intro p hp
      obtain ⟨C, _, rfl⟩ := Finset.mem_map.mp hp
      exact CNF.mem_occurrences.mpr ⟨C.property, hmem C⟩
    · simpa [conflictGraph] using isIndepSet_literalConflictGraph (lit := Prod.snd) (τ := τ)
        htags.injOn_range (Set.forall_mem_range.mpr htrue)
  · rintro ⟨s, hsub, hs⟩
    have hmem (p) (hp : p ∈ s) := CNF.mem_occurrences.mp (hsub hp)
    have hbij := bijOn_fst_of_isNIndepSet_conflictGraph (F := F) (fun p hp ↦ (hmem p hp).1) hs
    obtain ⟨τ, hτ⟩ := exists_assignment_of_isIndepSet_literalConflictGraph hs.isIndepSet
    refine ⟨τ, models_iff.mpr fun C hC ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := hbij.surjOn hC
    exact satisfies_of_mem (hmem p hp).2 (hτ p hp)

end TauCeti.Propositional
