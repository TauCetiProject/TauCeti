/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# Edge counts inside cliques and independent sets

For a finset `s` of vertices, `G.interedges s s` is the set of ordered adjacent pairs in `s`. It
consists of all pairs of distinct elements exactly when `s` is a clique, and is empty exactly when
`s` is independent. These are the two extreme values of the edge count `e(s, s)`, against which
discrepancy bounds such as the expander mixing lemma can be tested.

## Main results

* `SimpleGraph.interedges_self_eq_offDiag_iff`: `G.interedges s s = s.offDiag` if and only if `s`
  is a clique.
* `SimpleGraph.interedges_self_eq_empty_iff`: `G.interedges s s = ∅` if and only if `s` is
  independent.
* `SimpleGraph.IsClique.card_interedges_self`: a clique with `n` vertices has `n (n - 1)` ordered
  adjacent pairs.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V}

/-- A finset is a clique exactly when its ordered adjacent pairs are all the ordered pairs of
distinct elements. -/
@[simp]
theorem interedges_self_eq_offDiag_iff :
    G.interedges s s = s.offDiag ↔ G.IsClique s := by
  simp only [Finset.ext_iff, Prod.forall, mk_mem_interedges_iff, mem_offDiag, isClique_iff,
    Set.Pairwise, mem_coe]
  exact ⟨fun h a ha b hb hab ↦ ((h a b).2 ⟨ha, hb, hab⟩).2.2,
    fun h a b ↦ ⟨fun ⟨ha, hb, hab⟩ ↦ ⟨ha, hb, hab.ne⟩, fun ⟨ha, hb, hab⟩ ↦ ⟨ha, hb, h ha hb hab⟩⟩⟩

/-- A finset is independent exactly when it has no ordered adjacent pairs. -/
@[simp]
theorem interedges_self_eq_empty_iff :
    G.interedges s s = ∅ ↔ G.IsIndepSet s := by
  simp only [Finset.eq_empty_iff_forall_notMem, Prod.forall, mk_mem_interedges_iff,
    isIndepSet_iff, Set.Pairwise, mem_coe]
  exact ⟨fun h a ha b hb _ hab ↦ h a b ⟨ha, hb, hab⟩,
    fun h a b ⟨ha, hb, hab⟩ ↦ h ha hb hab.ne hab⟩

/-- A clique with `n` vertices has `n (n - 1)` ordered adjacent pairs. -/
theorem IsClique.card_interedges_self (h : G.IsClique s) :
    #(G.interedges s s) = #s * (#s - 1) := by
  rw [interedges_self_eq_offDiag_iff.2 h, offDiag_card, Nat.mul_sub_one]

end SimpleGraph
