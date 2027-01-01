/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers
import TauCeti.Data.Finset.ProdSlice

/-!
# The independence number of the box square of the pentagon

The box product `C₅ □ C₅` has independence number `10`. This is twice the independence number `5` of
the strong product `C₅ ⊠ C₅`, which has more edges and whose independent sets are the zero-error
codes of length two for the pentagon channel
(`SimpleGraph.indepNum_strongPow_cycleGraph_five_two`).

## Main results

* `SimpleGraph.indepNum_boxProd_cycleGraph_five`: `α(C₅ □ C₅) = 10`.
-/

public section

open Finset

namespace SimpleGraph

/-- The box product `C₅ □ C₅` has independence number `10`, attained by the pairs `(i, i)` and
`(i, i + 2)`: an independent set meets each of the five copies of `C₅` in at most two vertices. -/
theorem indepNum_boxProd_cycleGraph_five : (cycleGraph 5 □ cycleGraph 5).indepNum = 10 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph 5 □ cycleGraph 5).exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← sum_card_prodSlice]
    refine (sum_le_card_nsmul univ _ 2 fun i _ ↦ ?_).trans (by simp)
    have hi : (cycleGraph 5).IsIndepSet (s.prodSlice i : Set (Fin 5)) := by
      rw [coe_prodSlice]
      exact (boxProdRight _ _ i).toHom.isIndepSet_preimage hs.isIndepSet
    exact hi.card_le_indepNum.trans_eq (indepNum_cycleGraph (by decide))
  · set f : Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun p ↦ (p.2, p.2 + p.1)
    have hf : f.Injective := by
      rintro ⟨a, i⟩ ⟨b, j⟩ h
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_left_cancel h) rfl
    have hs : (cycleGraph 5 □ cycleGraph 5).IsIndepSet (({0, 2} ×ˢ univ).image f : Finset _) := by
      simp only [isIndepSet_iff, Set.Pairwise, mem_coe, boxProd_adj]
      decide
    have hcard : #(({0, 2} ×ˢ univ).image f) = 10 := by
      rw [card_image_of_injective _ hf, card_product, card_pair (by decide), card_univ,
        Fintype.card_fin]
    exact hcard ▸ hs.card_le_indepNum

end SimpleGraph
