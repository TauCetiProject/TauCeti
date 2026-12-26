/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
public import TauCeti.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Combinatorics.SimpleGraph.Clique

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Induced odd cycles and bipartiteness

A shortest odd cycle has no chord. Thus the odd cycle obstruction to bipartiteness can
always be taken to be an induced subgraph. In a triangle-free graph this gives an odd
hole, the obstruction used in the study of minimal imperfect graphs.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Walk

/-- A shortest odd cycle is chordless. -/
theorem IsCycle.isChordless_of_minimal_odd_length {v : V} {c : G.Walk v v} (hc : c.IsCycle)
    (ho : Odd c.length)
    (hmin : ∀ ⦃u : V⦄ (d : G.Walk u u), d.IsCycle → Odd d.length → c.length ≤ d.length) :
    c.IsChordless := by
  classical
  refine isChordless_iff_forall_mem_edges.mpr fun x y hx hy hxy ↦ ?_
  by_contra hmiss
  -- Start the cycle at x and cut at y. The chord closes each arc to a cycle.
  let r := c.rotate x hx
  have hr : r.IsCycle := hc.rotate hx
  have hyr : y ∈ r.support := (mem_support_rotate_iff c x hx).2 hy
  have hnr : s(x, y) ∉ r.edges := fun h ↦ hmiss ((c.rotate_edges x hx).perm.mem_iff.mp h)
  have hp : (cons hxy.symm (r.takeUntil y hyr)).IsCycle := by
    rw [cons_isCycle_iff, Sym2.eq_swap]
    exact ⟨hr.isPath_takeUntil hyr, fun h ↦ hnr (r.edges_takeUntil_subset_edges hyr h)⟩
  have hq : (cons hxy (r.dropUntil y hyr)).IsCycle :=
    (cons_isCycle_iff ..).2 ⟨hr.isPath_dropUntil hyr hxy.ne,
      fun h ↦ hnr (r.edges_dropUntil_subset_edges hyr h)⟩
  -- The two lengths sum to the original length plus two, and each is at least three.
  have hsum := (r.length_takeUntil_add_length_dropUntil hyr).trans (length_rotate c x hx)
  have hp₃ := hp.three_le_length
  have hq₃ := hq.three_le_length
  have hpmin := hmin _ hp
  have hqmin := hmin _ hq
  simp only [length_cons, Nat.odd_iff] at hp₃ hq₃ hpmin hqmin ho
  omega

end Walk

/-- Every non-bipartite graph contains an induced odd cycle of length at least three. -/
theorem exists_odd_cycleGraph_isIndContained_of_not_isBipartite (hG : ¬G.IsBipartite) :
    ∃ n, Odd n ∧ 2 < n ∧ cycleGraph n ⊴ G := by
  classical
  have hex : ∃ n, ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length = n := by
    rw [isBipartite_iff_forall_isCycle_even_length] at hG
    push Not at hG
    obtain ⟨v, c, hc, ho⟩ := hG
    exact ⟨_, v, c, hc, ho, rfl⟩
  obtain ⟨v, c, hc, ho, hlen⟩ := Nat.find_spec hex
  have hch := hc.isChordless_of_minimal_odd_length ho fun u d hd hodd ↦
    hlen.le.trans (Nat.find_min' hex ⟨u, d, hd, hodd, rfl⟩)
  exact ⟨_, ho, hc.three_le_length, hch.cycleGraph_isIndContained hc⟩

/-- A triangle-free graph that is not bipartite contains an odd hole. -/
theorem CliqueFree.exists_odd_cycleGraph_isIndContained_of_not_isBipartite
    (htri : G.CliqueFree 3) (hG : ¬G.IsBipartite) :
    ∃ n, 5 ≤ n ∧ Odd n ∧ cycleGraph n ⊴ G := by
  obtain ⟨n, ho, hn, he⟩ :=
    SimpleGraph.exists_odd_cycleGraph_isIndContained_of_not_isBipartite hG
  have hne : n ≠ 3 := by
    rintro rfl
    rw [cycleGraph_three_eq_top, ← completeGraph_eq_top] at he
    exact he.isContained.not_cliqueFree htri
  exact ⟨n, by obtain ⟨k, hk⟩ := ho; omega, ho, he⟩

end SimpleGraph
