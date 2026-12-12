/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.LiteralConflict
import Mathlib.Data.Finset.Sigma

/-!
# Satisfiability as an independent set of literal occurrences

A vertex records a clause and a literal. Distinct vertices conflict if they have the same clause
or their literals are complementary. A satisfying assignment selects one true literal per clause.
Conversely, any independent selection determines consistent truth values on the variables it
mentions. A selection as large as the formula therefore yields a model.

On the occurrences of a formula, the induced graph is the complement of the SAT-to-CLIQUE graph
in R. M. Karp, *Reducibility Among Combinatorial Problems* (1972), pp. 97–98.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*}

/-- All pairs of a clause of the formula and a literal of that clause. -/
def CNF.occurrences (F : CNF V) : Finset (Clause V × Literal V) :=
  (F.sigma fun C ↦ C).map (Equiv.sigmaEquivProd _ _).toEmbedding

/-- A pair belongs to the occurrences precisely when its clause occurs and contains its literal. -/
@[simp]
theorem CNF.mem_occurrences {F : CNF V} {p : Clause V × Literal V} :
    p ∈ F.occurrences ↔ p.1 ∈ F ∧ p.2 ∈ p.1 := by
  rw [CNF.occurrences, Finset.mem_map_equiv]
  exact Finset.mem_sigma

/-- The conflict graph on clause-literal pairs joins distinct vertices with the same clause or
complementary literals. -/
def conflictGraph (V : Type*) : SimpleGraph (Clause V × Literal V) :=
  literalConflictGraph Prod.fst Prod.snd

/-- The relation defining the conflict graph is already symmetric. -/
@[simp]
theorem conflictGraph_adj {p q : Clause V × Literal V} :
    (conflictGraph V).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2.negate) :=
  literalConflictGraph_adj _ _

instance [DecidableEq V] : DecidableRel (conflictGraph V).Adj :=
  inferInstanceAs (DecidableRel
    (literalConflictGraph (Prod.fst (α := Clause V) (β := Literal V)) Prod.snd).Adj)

/-- An independent set whose clauses belong to a formula contains at most as many vertices as
the formula has clauses. -/
theorem card_le_card_of_isIndepSet {F : CNF V} {s : Finset (Clause V × Literal V)}
    (hF : ∀ p ∈ s, p.1 ∈ F)
    (hs : (conflictGraph V).IsIndepSet (s : Set _)) :
    s.card ≤ F.card :=
  Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ hF p hp) (literalConflictGraph_injOn_tag hs)

/-- A CNF is satisfiable exactly when it has an independent set of occurrences whose cardinality
is the number of clauses. -/
theorem satisfiable_iff_exists_isIndepSet (F : CNF V) :
    Satisfiable (F : Set (Clause V)) ↔ ∃ s : Finset (Clause V × Literal V),
      (∀ p ∈ s, p.1 ∈ F ∧ p.2 ∈ p.1) ∧ (conflictGraph V).IsIndepSet (s : Set _) ∧
        s.card = F.card := by
  classical
  rw [satisfiable_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    choose pick hmem htrue using fun C : F ↦ satisfies_iff.mp (hτ.satisfies C.property)
    let vertex (C : F) := (C.val, pick C)
    have htags : Function.Injective (Prod.fst ∘ vertex) := Subtype.val_injective
    refine ⟨F.attach.map ⟨vertex, htags.of_comp⟩, ?_, ?_, by simp⟩
    · intro p hp
      obtain ⟨C, _, rfl⟩ := Finset.mem_map.mp hp
      exact ⟨C.property, hmem C⟩
    · rw [Finset.coe_map, Finset.coe_attach, Set.image_univ]
      exact literalConflictGraph_isIndepSet_range (lit := Prod.snd) (τ := τ) htags htrue
  · rintro ⟨s, hF, hs, hcard⟩
    have hsurj := Finset.surjOn_of_injOn_of_card_le Prod.fst
      (fun p hp ↦ (hF p hp).1) (literalConflictGraph_injOn_tag hs) hcard.ge
    obtain ⟨τ, hτ⟩ := literalConflictGraph_exists_assignment hs
    refine ⟨τ, models_iff.mpr fun C hC ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := hsurj hC
    exact satisfies_of_mem (hF p hp).2 (hτ p hp)

end TauCeti.Propositional
