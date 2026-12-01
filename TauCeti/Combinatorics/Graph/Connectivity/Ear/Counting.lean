/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Count
public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Isomorphism

import Mathlib.Algebra.BigOperators.Fin

/-!
# Further properties of ear counts

This file relates the number of displayed ears of a given kind to existence of such an ear and
shows that graph isomorphisms preserve these counts.
-/

public section

universe u v u' v'

namespace Graph.EarDecomposition

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- A kind has positive count exactly when some displayed ear has that kind. -/
theorem kindCount_pos_iff (d : G.EarDecomposition H) (kind : Graph.EarKind) :
    0 < d.kindCount kind ↔ ∃ i, d.kindAt i = kind := by
  rw [kindCount_def, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

variable {α' : Type u'} {β' : Type v'} {G' : Graph α' β'}

/-- Transporting an ear decomposition through a graph isomorphism preserves every kind count. -/
@[simp]
theorem kindCount_mapEarDecomposition (f : Iso G G') (d : G.EarDecomposition H)
    (kind : Graph.EarKind) : (f.mapEarDecomposition d).kindCount kind = d.kindCount kind := by
  rw [kindCount_def (f.mapEarDecomposition d) kind, kindCount_def d kind]
  calc
    _ = ∑ i, if (f.mapEarDecomposition d).kindAt i = kind then 1 else 0 := by simp
    _ = ∑ i, if d.kindAt i = kind then 1 else 0 := by
      apply Fintype.sum_equiv (finCongr (f.length_mapEarDecomposition d))
      intro i
      rw [f.kindAt_mapEarDecomposition d]
      simp [finCongr_apply]
    _ = _ := by simp

end Graph.EarDecomposition
