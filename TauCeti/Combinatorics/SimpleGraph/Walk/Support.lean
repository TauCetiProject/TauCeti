/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Finset.Card

/-!
# The number of vertices of a walk

A walk of length `n` visits at most `n + 1` vertices. If its ends lie in a set `B`, then at most
`n - 1` of them are outside `B`. This bounds the cost of joining two vertices of `B` by adding the
vertices of the walk.

## Main results

* `SimpleGraph.Walk.card_support_toFinset_sdiff_le`: a walk between vertices of `B` has at most
  `p.length - 1` vertices outside `B`.
-/

public section

open Finset

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- A walk `p` between vertices of `B` has at most `p.length - 1` vertices outside `B`. The ends may
be equal. -/
theorem card_support_toFinset_sdiff_le [DecidableEq V] {x y : V} (p : G.Walk x y) {B : Finset V}
    (hx : x ∈ B) (hy : y ∈ B) : #(p.support.toFinset \ B) ≤ p.length - 1 := by
  cases p with
  | nil => simp [hx]
  | cons h q =>
    have hsub : (cons h q).support.toFinset \ B ⊆ q.support.toFinset.erase y := by
      intro v hv
      rw [mem_sdiff, List.mem_toFinset, support_cons, List.mem_cons] at hv
      obtain ⟨rfl | hv, hvB⟩ := hv
      · exact absurd hx hvB
      · exact mem_erase.mpr ⟨fun h ↦ hvB (h ▸ hy), List.mem_toFinset.mpr hv⟩
    have h₁ := card_le_card hsub
    have h₂ := q.support.toFinset_card_le
    rw [card_erase_of_mem (by simp)] at h₁
    rw [length_support] at h₂
    rw [length_cons]
    lia

end SimpleGraph.Walk
