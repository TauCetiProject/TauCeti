/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Energy
import Mathlib.Tactic.NormNum

/-!
# Regression examples: the size-weighted energy of a uniform hypergraph

These examples compute box densities and the size-weighted energy of the complete `3`-uniform
hypergraph on three vertices, through public statements only. They check that the box of a
repeated part keeps every ordered tuple in its denominator: only the `3! = 6` injective tuples
among the `3³ = 27` tuples of the box `V × V × V` form an edge.

* The box density of `V × V × V` is `6 / 27 = 2 / 9`, not `1`.
* The partition into one part has energy `(2 / 9)² = 4 / 81`.
-/

open Finset TauCeti TauCeti.UniformHypergraph

public section

namespace TauCeti.Examples.HypergraphEnergy

/-- The box `V × V × V` of the complete `3`-uniform hypergraph on three vertices has density
`2 / 9`: six of its twenty-seven ordered tuples have distinct entries. -/
theorem boxDensity_complete_univ : (complete 3 (Fin 3)).boxDensity (fun _ ↦ univ) = 2 / 9 := by
  have h : #((complete 3 (Fin 3)).boxEdges fun _ ↦ univ) = 6 := by
    have hset : (complete 3 (Fin 3)).boxEdges (fun _ ↦ univ) =
        univ.filter fun x : Fin 3 → Fin 3 ↦ #(univ.image x) = 3 := by
      ext x
      simp [mem_edges_complete]
    rw [hset]
    decide
  rw [boxDensity_def, h]
  norm_num

-- The partition into one part has energy `(2 / 9)² = 4 / 81`.
example : (complete 3 (Fin 3)).weightedEnergy ⊤ = 4 / 81 := by
  have hpart (x : Fin 3 → Fin 3) :
      (⊤ : Finpartition (univ : Finset (Fin 3))).part ∘ x = fun _ ↦ univ :=
    funext fun i ↦ Finpartition.part_top (mem_univ (x i))
  simp only [weightedEnergy_eq_sum_part, hpart, boxDensity_complete_univ, sum_const, card_univ,
    Fintype.card_pi, Fintype.card_fin]
  norm_num

end TauCeti.Examples.HypergraphEnergy
