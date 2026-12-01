/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Count
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Isomorphism

/-!
# Ear counts under graph isomorphisms

This file shows that transporting an ear decomposition through a graph isomorphism preserves the
number of displayed ears of each kind.
-/

public section

universe u v u' v'

namespace Graph.EarDecomposition

variable {α : Type u} {β : Type v} {G H : Graph α β}
variable {α' : Type u'} {β' : Type v'} {G' : Graph α' β'}

/-- Transporting an ear decomposition through a graph isomorphism preserves every kind count. -/
@[simp]
theorem kindCount_mapEarDecomposition (f : Iso G G') (d : G.EarDecomposition H)
    (kind : Graph.EarKind) : (f.mapEarDecomposition d).kindCount kind = d.kindCount kind := by
  rw [kindCount_def, kindCount_def]
  exact Finset.card_equiv (finCongr (f.length_mapEarDecomposition d)) fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply]
    rw [f.kindAt_mapEarDecomposition d]

end Graph.EarDecomposition
