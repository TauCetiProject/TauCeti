/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Walk.InducedPath
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.Deletion
import TauCeti.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Connectivity and longest induced paths

Inside a finite connected vertex set we can choose a longest induced path. If its length
is at least two, deleting either end preserves preconnectedness. For simultaneous deletion
the only possible obstruction comes from common neighbours of the ends avoiding the interior.
These deletions are used in the induction of the Roussel–Rubio lemma.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {u v : V}

/-- Two distinct nonadjacent vertices joined within a finite set ensure
that a longest induced path in the set has length at least two. -/
theorem Reachable.exists_longest_isInducedPath {hu : u ∈ X} {hv : v ∈ X}
    (hX : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) (hf : X.Finite)
    (hne : u ≠ v) (hn : ¬G.Adj u v) :
    ∃ (a b : V) (q : G.Walk a b), q.IsInducedPath ∧ 2 ≤ q.length ∧
      (∀ w ∈ q.support, w ∈ X) ∧
      ∀ {s t : V} (r : G.Walk s t), r.IsInducedPath → (∀ w ∈ r.support, w ∈ X) →
        r.length ≤ q.length := by
  obtain ⟨a, b, q, hq, hsub, hmax⟩ := G.exists_longest_isInducedPath hf ⟨u, hu⟩
  obtain ⟨r⟩ := hX
  obtain ⟨p, hp, hc, hs⟩ := Walk.exists_isPath_isChordless_of_forall_mem_support _
    r.forall_mem_support_map_induce
  have hi : p.IsInducedPath := ⟨hp, hc⟩
  refine ⟨a, b, q, hq, ?_, hsub, hmax⟩
  have h₀ := Walk.not_nil_iff_lt_length.mp (hp.nil_iff_eq.not.mpr hne)
  have h₁ := hi.adj_iff_length_eq_one.not.mp hn
  have := hmax p hi hs
  omega

namespace Walk

/-- Deleting either or both ends of an induced path maximal under extension preserves
preconnectedness provided that, when deleting both, every common neighbour
off the path sees an interior vertex. -/
theorem IsInducedPath.preconnected_induce_of_maximal {q : G.Walk u v}
    (hq : q.IsInducedPath) (hl : 2 ≤ q.length) (hs : ∀ w ∈ q.support, w ∈ X)
    (hmax : ∀ {s t : V} (r : G.Walk s t), r.IsInducedPath → (∀ w ∈ r.support, w ∈ X) →
      q.support ⊆ r.support → r.length ≤ q.length)
    (hX : (G.induce X).Preconnected) (hYX : Y ⊆ X) (hd : X \ {u, v} ⊆ Y)
    (hboth : u ∉ Y → v ∉ Y → ∀ z ∈ X, z ∉ q.support → G.Adj u z → G.Adj v z →
      ∃ w ∈ q.interior, G.Adj w z) : (G.induce Y).Preconnected := by
  apply hq.isPath.preconnected_induce_of_boundary hl hs hX hYX hd
  intro x hxY hxm e
  by_contra! hn
  have hno (w) (hw : w ∈ q.interior) : ¬G.Adj w x := by
    obtain ⟨hm, hu, hv⟩ := mem_interior.mp hw
    exact hn w hm (hd ⟨hs w hm, by simp [hu, hv]⟩)
  have hx := hYX hxY
  have ext {a b : V} {p : G.Walk a b} (hp : p.IsInducedPath) (hm : p.support.Perm q.support)
      (hi : p.interior = q.interior) (he : p.length = q.length) (h : G.Adj b x) : G.Adj a x := by
    by_contra hax
    have hp' := hp.concat h (fun h ↦ hxm (hm.mem_iff.mp h)) fun w hw hwb hwx ↦
      hno w (hi ▸ mem_interior.mpr ⟨hw, G.ne_of_adj_of_not_adj hwx hax, hwb⟩) hwx
    have := hmax _ hp' (by simp [hm.mem_iff]; grind)
      (fun w hw ↦ by simp [hm.mem_iff, hw])
    simp [he] at this
  have hu := e.elim id (ext hq (.refl _) rfl rfl)
  have hv := e.elim (ext hq.reverse (by simp) (by simp) (by simp)) id
  obtain ⟨w, hw, h⟩ := hboth (fun h ↦ hn u q.start_mem_support h hu)
    (fun h ↦ hn v q.end_mem_support h hv) x hx hxm hu hv
  exact hno w hw h

end Walk

end SimpleGraph
