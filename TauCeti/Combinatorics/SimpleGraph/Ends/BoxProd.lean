/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.Ends.Basic
import TauCeti.Combinatorics.SimpleGraph.Prod

/-!
# The box product of two infinite connected graphs has one end

If `G` and `H` are infinite and connected, then the complement of every finite box `K × L` in the
box product `G □ H` is connected (`SimpleGraph.Preconnected.boxProd_induce_compl_prod`).
Since every finite set of vertices lies in a finite box, `G □ H` has exactly one end. For example,
the square lattice has one end, although each of its factors has two. The graphs need not be locally
finite.

## Main results

* `SimpleGraph.card_end_boxProd_eq_one`: `G □ H` has exactly one end.
-/

public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **The box product of two infinite connected graphs has exactly one end.** -/
theorem card_end_boxProd_eq_one [Infinite V] [Infinite W] (hG : G.Preconnected)
    (hH : H.Preconnected) : ENat.card (G □ H).end = 1 := by
  classical
  refine card_end_eq_one_of_preconnected_induce_compl
    (F := fun B : Finset V × Finset W ↦ (B.1 : Set V) ×ˢ (B.2 : Set W))
    (fun B ↦ B.1.finite_toSet.prod B.2.finite_toSet)
    (fun K ↦ ⟨(K.image Prod.fst, K.image Prod.snd), fun p hp ↦
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩⟩)
    fun B ↦ hG.boxProd_induce_compl_prod hH
      B.1.finite_toSet.infinite_compl.nonempty B.2.finite_toSet.infinite_compl.nonempty

end SimpleGraph
