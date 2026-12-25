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

Without the condition at `v`, `SimpleGraph.induceComplEquiv` identifies the graphs with no edge
between `s` and its complement with pairs of arbitrary graphs on `s` and on its complement.
-/

public section

namespace SimpleGraph

variable {V : Type*} {s : Set V}

/-- A graph with no edge between `s` and its complement amounts to a graph on `s` and a graph on
the complement, the two induced graphs. -/
def induceComplEquiv :
    {G : SimpleGraph V // ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w} ≃
      SimpleGraph s × SimpleGraph ↥sᶜ where
  toFun G := (G.val.induce s, G.val.induce sᶜ)
  invFun p := ⟨p.1.spanningCoe ⊔ p.2.spanningCoe, fun _ hv _ hw h ↦ (sup_adj _ _ _ _).1 h |>.elim
    (fun h ↦ hw (Subgraph.mem_of_adj_spanningCoe _ h.symm))
    (fun h ↦ Subgraph.mem_of_adj_spanningCoe _ h hv)⟩
  left_inv G := by
    ext v w
    have hvw := G.property v
    have hwv := G.property w
    have hsymm := G.val.adj_comm v w
    by_cases hv : v ∈ s <;> by_cases hw : w ∈ s <;> simp_all
  right_inv p := Prod.ext
    (induce_spanningCoe_sup_of_disjoint _ _ disjoint_compl_right)
    ((congrArg (fun K : SimpleGraph V ↦ K.induce sᶜ)
      (sup_comm p.1.spanningCoe p.2.spanningCoe)).trans
        (induce_spanningCoe_sup_of_disjoint _ _ disjoint_compl_left))

/-- The two factors are the induced graphs on `s` and on its complement. -/
@[simp] theorem induceComplEquiv_apply
    (G : {G : SimpleGraph V // ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w}) :
    induceComplEquiv G = (G.val.induce s, G.val.induce sᶜ) := (rfl)

/-- The inverse puts both graphs on the ambient vertex type and takes their union. -/
@[simp] theorem induceComplEquiv_symm_apply_coe (p : SimpleGraph s × SimpleGraph ↥sᶜ) :
    (induceComplEquiv.symm p).val = p.1.spanningCoe ⊔ p.2.spanningCoe :=
  (rfl)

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
    -- No edge leaves a component, so this is a case of `induceComplEquiv`.
    have h := congrArg Subtype.val (induceComplEquiv.symm_apply_apply
      ⟨G, fun _ hv _ hw h ↦ hw (((G.connectedComponentMk v).mem_supp_congr_adj h).1 hv)⟩)
    exact h)
  right_inv p :=
    have h := induceComplEquiv.apply_symm_apply (p.1.val, p.2)
    Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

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
