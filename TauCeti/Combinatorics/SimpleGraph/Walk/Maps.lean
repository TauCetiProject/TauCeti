/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Mapping concatenated walks and induced walks

Walk maps commute with adding a final edge. Mapping a walk from an induced graph back to
its ambient graph keeps every vertex in the inducing set. Transferring a walk to another graph
with the same edges keeps the vertex at each position. These facts let path constructions
transport one-edge extensions and control the vertices used by the transported path.
-/

public section

namespace SimpleGraph.Walk

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Mapping a walk commutes with adding its final edge. -/
@[simp]
theorem map_concat (f : G →g H) {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).map f = (p.map f).concat (f.map_adj h) := by
  simp only [concat_eq_append, map_append, map_cons, map_nil]

/-- Transferring a walk to another graph keeps the vertex at each position. -/
@[simp]
theorem getVert_transfer {K : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : ∀ e ∈ p.edges, e ∈ K.edgeSet) (n : ℕ) : (p.transfer K h).getVert n = p.getVert n := by
  induction p generalizing n with
  | nil => rfl
  | cons _ _ ih =>
    cases n with
    | zero => simp
    | succ n => exact (getVert_cons_succ _ _).trans (ih _ n)

/-- All vertices of an induced walk mapped to the ambient graph lie in the inducing set. -/
theorem forall_mem_support_map_induce {s : Set V} {u v : s} (p : (G.induce s).Walk u v) :
    ∀ x ∈ (p.map (Embedding.induce s).toHom).support, x ∈ s := by
  simp only [support_map, List.forall_mem_map]
  exact fun x _ ↦ x.property

end SimpleGraph.Walk
