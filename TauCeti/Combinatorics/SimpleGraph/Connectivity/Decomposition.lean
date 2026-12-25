/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Splitting a graph along a connected component

For a fixed vertex `v ∈ s`, `SimpleGraph.connectedComponentSuppEquiv` identifies graphs
whose component at `v` has vertex set `s` with pairs consisting of a connected graph
on `s` and any graph on its complement. The identification works on arbitrary vertex
types, so in particular it can be used to count the graphs with a prescribed component.
-/

public section

namespace SimpleGraph

variable {V : Type*} {s : Set V}

/-- A graph whose component at `v` has prescribed vertex set `s` amounts to
a connected graph on `s` and an arbitrary graph on its complement. -/
def connectedComponentSuppEquiv {v : V} (hv : v ∈ s) :
    {G : SimpleGraph V // (G.connectedComponentMk v).supp = s} ≃
      {G : SimpleGraph s // G.Connected} × SimpleGraph ↥sᶜ where
  toFun G := (⟨G.val.induce s, by
    obtain ⟨G, rfl⟩ := G
    exact (G.connectedComponentMk v).maximal_connected_induce_supp.prop⟩, G.val.induce sᶜ)
  invFun p := ⟨p.1.val.spanningCoe ⊔ p.2.spanningCoe,
    p.1.property.preconnected.supp_connectedComponentMk_sup_spanningCoe p.2 disjoint_compl_right hv⟩
  left_inv G := Subtype.ext (by
    obtain ⟨G, rfl⟩ := G
    exact (G.connectedComponentMk v).spanningCoe_induce_sup_compl)
  right_inv p := Prod.ext
    (Subtype.ext (induce_spanningCoe_sup_of_disjoint _ _ disjoint_compl_right))
    ((congrArg (fun K : SimpleGraph V ↦ K.induce sᶜ)
      (sup_comm p.1.val.spanningCoe p.2.spanningCoe)).trans
        (induce_spanningCoe_sup_of_disjoint _ _ disjoint_compl_left))

/-- The first factor is the induced graph on the component. -/
@[simp] theorem connectedComponentSuppEquiv_apply_fst_coe {v : V} (hv : v ∈ s)
    (G : {G : SimpleGraph V // (G.connectedComponentMk v).supp = s}) :
    (connectedComponentSuppEquiv hv G).1.val = G.val.induce s := (rfl)

/-- The second factor is the induced graph on the complement. -/
@[simp] theorem connectedComponentSuppEquiv_apply_snd {v : V} (hv : v ∈ s)
    (G : {G : SimpleGraph V // (G.connectedComponentMk v).supp = s}) :
    (connectedComponentSuppEquiv hv G).2 = G.val.induce sᶜ := (rfl)

/-- The inverse puts both graphs on the ambient vertex type and takes their union. -/
@[simp] theorem connectedComponentSuppEquiv_symm_apply_coe {v : V} (hv : v ∈ s)
    (p : {G : SimpleGraph s // G.Connected} × SimpleGraph ↥sᶜ) :
    ((connectedComponentSuppEquiv hv).symm p).val = p.1.val.spanningCoe ⊔ p.2.spanningCoe :=
  (rfl)

end SimpleGraph
