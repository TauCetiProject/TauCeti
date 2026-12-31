/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.MultiDigraph.Basic

/-!
# Serre graphs as multidigraphs

Forgetting the edge reversal turns a Serre graph `Γ : TauCeti.SerreGraph` into its underlying
directed multigraph `Γ.toMultiDigraph : TauCeti.MultiDigraph Γ.V Γ.E`, keeping the same vertices,
darts, source map, and target map. This allows multidigraph constructions—such as degrees, incident
edges, and walks—to be applied directly to a Serre graph without importing path or free-group
theory.
-/

public section

namespace TauCeti.SerreGraph

variable (Γ : SerreGraph)

/-- The underlying directed multigraph of a Serre graph, forgetting the edge reversal. -/
def toMultiDigraph : MultiDigraph Γ.V Γ.E where
  src := Γ.src
  tgt := Γ.tgt

@[simp]
theorem toMultiDigraph_src (d : Γ.E) : Γ.toMultiDigraph.src d = Γ.src d :=
  (rfl)

@[simp]
theorem toMultiDigraph_tgt (d : Γ.E) : Γ.toMultiDigraph.tgt d = Γ.tgt d :=
  (rfl)

end TauCeti.SerreGraph
