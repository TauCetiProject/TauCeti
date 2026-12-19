/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Intersections of longest cycles

This file develops arc decompositions of cycles and lower bounds on the intersection of two
longest cycles in `2`- and `3`-vertex-connected finite graphs.

## Main results

* `SimpleGraph.exists_isCycle_forall_length_le`: a finite graph containing a cycle has a longest
  cycle.
* `SimpleGraph.not_disjoint_of_longest_cycles`: any two longest cycles in a `2`-vertex-connected
  finite graph share at least one vertex.
* `SimpleGraph.not_inter_eq_singleton_of_longest_cycles`: any two longest cycles in a
  `2`-vertex-connected finite graph share at least two vertices.
* `SimpleGraph.exists_forall_walk_mem_of_longest_cycles_inter_two`: if two longest cycles of a
  finite graph meet in exactly two vertices, those two vertices separate the graph.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Chapter 3, Exercise 19.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Arcs of cycles -/

section Arcs

variable [DecidableEq V] {u v : V}

/-- The support of a cycle has as many vertices as the cycle has edges. -/
theorem IsCycle.card_support_toFinset {c : G.Walk u u} (hc : c.IsCycle) :
    #c.support.toFinset = c.length := by
  have h := hc.support_nodup
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]
    omega
  rw [← hlen, ← List.toFinset_card_of_nodup h]
  congr 1
  rw [← List.cons_head_tail (Walk.support_ne_nil c)]
  rw [List.toFinset_cons, Walk.head_support, List.tail_cons,
    Finset.insert_eq_of_mem (List.mem_toFinset.2 (c.end_mem_tail_support hc.not_nil))]


/-- The two arcs of a walk on either side of one of its vertices have lengths adding up to the
length of the walk. -/
theorem length_takeUntil_add_length_dropUntil {a b w : V} (p : G.Walk a b)
    (hw : w ∈ p.support) :
    (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
  have h1 := congrArg Walk.length (Walk.take_spec p hw)
  rw [Walk.length_append] at h1
  exact h1



/-- The arc of a cycle from a vertex on it back to the base is a path. -/
theorem IsCycle.isPath_dropUntil {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support)
    (huv : u ≠ v) : (c.dropUntil v hv).IsPath := by
  have hc' : ((c.takeUntil v hv).append (c.dropUntil v hv)).IsCycle := by
    rwa [Walk.take_spec]
  exact hc'.isPath_of_append_right (Walk.not_nil_of_ne huv)


/-- A vertex of the first arc of a cycle from the base to `v` lies on the cycle. -/
theorem support_takeUntil_subset {a b w : V} (p : G.Walk a b) (hw : w ∈ p.support) {x : V}
    (hx : x ∈ (p.takeUntil w hw).support) : x ∈ p.support :=
  Walk.support_takeUntil_subset_support p hw hx

/-- A vertex of the second arc of a cycle from `v` back to the base lies on the cycle. -/
theorem support_dropUntil_subset {a b w : V} (p : G.Walk a b) (hw : w ∈ p.support) {x : V}
    (hx : x ∈ (p.dropUntil w hw).support) : x ∈ p.support :=
  Walk.support_dropUntil_subset_support p hw hx


/-- A vertex of a cycle lies on one of the two arcs from the base to another vertex `v`. -/
theorem IsCycle.mem_support_takeUntil_or_dropUntil {c : G.Walk u u} {v : V}
    (hv : v ∈ c.support) {x : V} (hx : x ∈ c.support) :
    x ∈ (c.takeUntil v hv).support ∨ x ∈ (c.dropUntil v hv).support := by
  have := congrArg Walk.support (Walk.take_spec c hv)
  rw [← this, Walk.mem_support_append_iff] at hx
  exact hx

/-- A vertex of a cycle lying on both arcs from the base to `v` is the base or `v`. -/
theorem IsCycle.eq_or_eq_of_mem_support_takeUntil_of_mem_support_dropUntil {c : G.Walk u u}
    (hc : c.IsCycle) {v : V} (hv : v ∈ c.support) {x : V}
    (h1 : x ∈ (c.takeUntil v hv).support) (h2 : x ∈ (c.dropUntil v hv).support) :
    x = u ∨ x = v := by
  by_contra hx
  push Not at hx
  have hnodup := hc.support_nodup
  have hspec := congrArg (fun w : G.Walk u u ↦ w.support.tail) (Walk.take_spec c hv)
  simp only [Walk.tail_support_append] at hspec
  rw [← hspec, List.nodup_append'] at hnodup
  have hx1 : x ∈ (c.takeUntil v hv).support.tail :=
    ((c.takeUntil v hv).mem_support_iff.1 h1).resolve_left hx.1
  have hx2 : x ∈ (c.dropUntil v hv).support.tail :=
    ((c.dropUntil v hv).mem_support_iff.1 h2).resolve_left hx.2
  exact hnodup.2.2 hx1 hx2

end Arcs


/-! ### Longest cycles -/

/-- A finite graph with a cycle has a longest cycle. -/
theorem exists_isCycle_forall_length_le [Finite V] (h : ∃ (u : V) (c : G.Walk u u), c.IsCycle) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      ∀ (w : V) (d : G.Walk w w), d.IsCycle → d.length ≤ c.length := by
  classical
  let L : Finset ℕ := (Finset.range (Nat.card V + 1)).filter
    fun n ↦ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n
  have hL : L.Nonempty := by
    obtain ⟨u, c, hc⟩ := h
    refine ⟨c.length, ?_⟩
    simp only [L, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le hc.length_le_natCard, u, c, hc, rfl⟩
  obtain ⟨n, hn, hmax⟩ := L.exists_max_image id hL
  simp only [L, mem_filter, mem_range] at hn
  obtain ⟨-, u, c, hc, rfl⟩ := hn
  refine ⟨u, c, hc, fun w d hd ↦ ?_⟩
  have hdL : d.length ∈ L := by
    simp only [L, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le hd.length_le_natCard, w, d, hd, rfl⟩
  exact hmax _ hdL



/-! ### Two arcs between the same pair of vertices -/

section TwoArcs

variable {u v : V}

/-- A path of length at least two has an internal vertex. -/
theorem exists_mem_support_ne_ne_of_two_le_length {u v : V} {P : G.Walk u v} (hP : P.IsPath)
    (h : 2 ≤ P.length) : ∃ x ∈ P.support, x ≠ u ∧ x ≠ v := by
  cases P with
  | nil => simp at h
  | cons hadj q =>
    refine ⟨(Walk.cons hadj q).snd, by simp, ?_, ?_⟩
    · simp [hadj.ne.symm]
    · intro hsnd
      simp only [Walk.snd_cons] at hsnd
      subst hsnd
      -- `q` is a path from `u` to `u`, hence trivial, so the walk has length one
      have hq : q.IsPath := hP.of_cons
      have hnil : q = Walk.nil := by
        by_contra hne
        have hnil : ¬q.Nil := fun hn ↦ hne hn.eq_nil
        exact hq.start_notMem_tail_support (q.end_mem_tail_support hnil)
      subst hnil
      simp [Walk.length_cons] at h

/-- Two paths from `u` to `v` whose supports meet only at `u` and `v`, of total length at least
three, form a cycle. -/
theorem isCycle_append_reverse_of_inter {P Q : G.Walk u v} (hP : P.IsPath) (hQ : Q.IsPath)
    (hint : ∀ x ∈ P.support, x ∈ Q.support → x = u ∨ x = v) (hlen : 3 ≤ P.length + Q.length) :
    (P.append Q.reverse).IsCycle := by
  refine Walk.InternallyDisjoint.isCycle_append_reverse
    (Walk.internallyDisjoint_def.2 hint) hP hQ ?_
  rintro rfl
  by_cases h2 : 2 ≤ P.length
  · obtain ⟨x, hx, hxu, hxv⟩ := exists_mem_support_ne_ne_of_two_le_length hP h2
    exact (hint x hx hx).elim hxu hxv
  · omega

end TwoArcs


/-! ### Longest cycles in two-connected graphs -/

/-- Two vertex-disjoint cycles in a `2`-vertex-connected graph are joined by two vertex-disjoint
paths from the first to the second. -/
theorem exists_two_disjoint_paths_of_disjoint_cycles [Finite V] [DecidableEq V]
    (hG : G.IsVertexConnected 2) {u w : V} {c : G.Walk u u} {d : G.Walk w w}
    (hc : c.IsCycle) (hd : d.IsCycle) :
    ∃ (a b : Fin 2 → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ c.support.toFinset) ∧ (∀ i, b i ∈ d.support.toFinset) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ x ∈ (P i).support, x ≠ a i → x ≠ b i →
        x ∉ c.support.toFinset ∧ x ∉ d.support.toFinset) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  refine (forall_exists_walk_iff_exists_paths c.support.toFinset d.support.toFinset 2).1 ?_
  intro X hX
  -- some vertex of `c` and some vertex of `d` survive the deletion of `X`
  have hcA : ∃ a ∈ c.support.toFinset, a ∉ X := by
    by_contra h
    push Not at h
    have := card_le_card (show c.support.toFinset ⊆ X from fun a ha ↦ h a ha)
    rw [IsCycle.card_support_toFinset hc] at this
    have := hc.three_le_length
    omega
  have hdB : ∃ b ∈ d.support.toFinset, b ∉ X := by
    by_contra h
    push Not at h
    have := card_le_card (show d.support.toFinset ⊆ X from fun a ha ↦ h a ha)
    rw [IsCycle.card_support_toFinset hd] at this
    have := hd.three_le_length
    omega
  obtain ⟨a, ha, haX⟩ := hcA
  obtain ⟨b, hb, hbX⟩ := hdB
  rw [List.mem_toFinset] at ha hb
  -- fewer than two deleted vertices leave the graph preconnected
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1
    (hG.isVertexReachable a b) (s := (X : Set V)) (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hX) (by simpa using haX) (by simpa using hbX)
  exact ⟨a, List.mem_toFinset.2 ha, b, List.mem_toFinset.2 hb, p,
    fun x hx hxX ↦ hp x hx (by simpa using hxX)⟩


/-- A cycle through two distinct vertices splits into two paths between them whose lengths add up
to the length of the cycle, and which together contain every vertex of the cycle. -/
theorem IsCycle.exists_two_paths {u x y : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
    ∃ P Q : G.Walk x y, P.IsPath ∧ Q.IsPath ∧ P.length + Q.length = c.length ∧
      (∀ z ∈ P.support, z ∈ c.support) ∧ (∀ z ∈ Q.support, z ∈ c.support) ∧
      (∀ z ∈ c.support, z ∈ P.support ∨ z ∈ Q.support) ∧
      (∀ z ∈ P.support, z ∈ Q.support → z = x ∨ z = y) := by
  classical
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hy' : y ∈ c'.support := (Walk.mem_support_rotate_iff c x hx).2 hy
  have hlen : c'.length = c.length := Walk.length_rotate c x hx
  refine ⟨c'.takeUntil y hy', (c'.dropUntil y hy').reverse, hc'.isPath_takeUntil hy',
    (Walk.isPath_reverse_iff _).2 (IsCycle.isPath_dropUntil hc' hy' hxy), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Walk.length_reverse, length_takeUntil_add_length_dropUntil, hlen]
  · intro z hz
    exact (Walk.mem_support_rotate_iff c x hx).1 (support_takeUntil_subset c' hy' hz)
  · intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact (Walk.mem_support_rotate_iff c x hx).1 (support_dropUntil_subset c' hy' hz)
  · intro z hz
    have hz' : z ∈ c'.support := (Walk.mem_support_rotate_iff c x hx).2 hz
    rcases IsCycle.mem_support_takeUntil_or_dropUntil hy' hz' with h | h
    · exact .inl h
    · exact .inr (by rwa [Walk.support_reverse, List.mem_reverse])
  · intro z hzP hzQ
    rw [Walk.support_reverse, List.mem_reverse] at hzQ
    exact IsCycle.eq_or_eq_of_mem_support_takeUntil_of_mem_support_dropUntil hc' hy' hzP hzQ


/-- Two vertex-disjoint longest cycles cannot exist in a `2`-vertex-connected graph: the two
connecting paths and the longer arcs of each cycle give a longer cycle. -/
theorem not_disjoint_of_longest_cycles [Finite V] [DecidableEq V] (hG : G.IsVertexConnected 2)
    {u w : V} {c : G.Walk u u} {d : G.Walk w w} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (z : V) (e : G.Walk z z), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (z : V) (e : G.Walk z z), e.IsCycle → e.length ≤ d.length)
    (hdisj : Disjoint c.support.toFinset d.support.toFinset) : False := by
  classical
  obtain ⟨a, b, P, ha, hb, hP, hint, hdisjP⟩ :=
    exists_two_disjoint_paths_of_disjoint_cycles hG hc hd
  have ha01 : a 0 ≠ a 1 := by
    intro h
    have h0 : a 0 ∈ (P 0).support := (P 0).start_mem_support
    have h1 : a 0 ∈ (P 1).support := by rw [h]; exact (P 1).start_mem_support
    exact hdisjP (by decide) h0 h1
  have hb01 : b 0 ≠ b 1 := by
    intro h
    have h0 : b 0 ∈ (P 0).support := (P 0).end_mem_support
    have h1 : b 0 ∈ (P 1).support := by rw [h]; exact (P 1).end_mem_support
    exact hdisjP (by decide) h0 h1
  obtain ⟨C₁, C₂, hC₁, hC₂, hCsum, hC₁c, hC₂c, hCcov, hCint⟩ :=
    IsCycle.exists_two_paths hc (List.mem_toFinset.1 (ha 0)) (List.mem_toFinset.1 (ha 1)) ha01
  obtain ⟨D₁, D₂, hD₁, hD₂, hDsum, hD₁d, hD₂d, hDcov, hDint⟩ :=
    IsCycle.exists_two_paths hd (List.mem_toFinset.1 (hb 0)) (List.mem_toFinset.1 (hb 1)) hb01
  -- choose the longer arc of each cycle
  wlog hClen : C₂.length ≤ C₁.length generalizing C₁ C₂
  · exact this C₂ C₁ hC₂ hC₁ (by omega) hC₂c hC₁c (fun z hz ↦ (hCcov z hz).symm)
      (fun z h1 h2 ↦ hCint z h2 h1) (by omega)
  wlog hDlen : D₂.length ≤ D₁.length generalizing D₁ D₂
  · exact this D₂ D₁ hD₂ hD₁ (by omega) hD₂d hD₁d (fun z hz ↦ (hDcov z hz).symm)
      (fun z h1 h2 ↦ hDint z h2 h1) (by omega)
  -- the cycle `a 0 -C₁- a 1 -P 1- b 1 -D₁⁻- b 0 -P 0⁻- a 0`
  have hcd : ∀ z, z ∈ c.support → z ∈ d.support → False := fun z hz hz' ↦
    Finset.disjoint_left.1 hdisj (List.mem_toFinset.2 hz) (List.mem_toFinset.2 hz')
  -- vertices of the connecting paths other than their ends lie on neither cycle
  have hPint : ∀ i, ∀ z ∈ (P i).support, z ∉ c.support.toFinset ∧ z ∉ d.support.toFinset ∨
      z = a i ∨ z = b i := by
    intro i z hz
    by_cases h1 : z = a i
    · exact .inr (.inl h1)
    by_cases h2 : z = b i
    · exact .inr (.inr h2)
    exact .inl (hint i z hz h1 h2)
  have hAB : ∀ z ∈ (C₁.append (P 1)).support, z ∈ ((P 0).append D₁).support →
      z = a 0 ∨ z = b 1 := by
    intro z hzA hzB
    rw [Walk.mem_support_append_iff] at hzA hzB
    have ha1c : a 1 ∈ c.support := List.mem_toFinset.1 (ha 1)
    have hb0d : b 0 ∈ d.support := List.mem_toFinset.1 (hb 0)
    rcases hzA with hzC | hzP1
    · have hzc : z ∈ c.support := hC₁c z hzC
      rcases hzB with hzP0 | hzD
      · rcases hPint 0 z hzP0 with ⟨hnc, -⟩ | h | h
        · exact (hnc (List.mem_toFinset.2 hzc)).elim
        · exact .inl h
        · subst h; exact (hcd _ hzc hb0d).elim
      · exact (hcd z hzc (hD₁d z hzD)).elim
    · rcases hzB with hzP0 | hzD
      · -- both on connecting paths
        by_cases hzz : z = a 1 ∨ z = b 1
        · rcases hzz with hza | hzb
          · subst hza
            rcases hPint 0 _ hzP0 with ⟨hnc, -⟩ | h | h
            · exact (hnc (List.mem_toFinset.2 ha1c)).elim
            · exact (ha01 h.symm).elim
            · exact (hcd _ ha1c (h ▸ hb0d)).elim
          · exact .inr hzb
        · push Not at hzz
          have hznot := hint 1 z hzP1 hzz.1 hzz.2
          by_cases h0 : z = a 0 ∨ z = b 0
          · rcases h0 with rfl | rfl
            · exact .inl rfl
            · exact (hznot.2 (List.mem_toFinset.2 hb0d)).elim
          · push Not at h0
            exact ((hdisjP (by decide)) (a := z) hzP0 hzP1).elim
      · have hzd : z ∈ d.support := hD₁d z hzD
        rcases hPint 1 z hzP1 with ⟨-, hnd⟩ | h | h
        · exact (hnd (List.mem_toFinset.2 hzd)).elim
        · exact (hcd _ (h ▸ ha1c) hzd).elim
        · exact .inr h
  have hApath : (C₁.append (P 1)).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hC₁, (hP 1).tail, ?_⟩
    rw [List.disjoint_left]
    intro z hzC hzP
    have hzP' : z ∈ (P 1).support := List.mem_of_mem_tail hzP
    have hzc := hC₁c z hzC
    rcases hPint 1 z hzP' with ⟨hnc, -⟩ | h | h
    · exact hnc (List.mem_toFinset.2 hzc)
    · -- `z = a 1`, but the tail of `P 1` does not contain its start unless...
      have := (hP 1).support_nodup
      rw [← Walk.cons_tail_support (P 1)] at this
      exact (List.nodup_cons.1 this).1 (h ▸ hzP)
    · subst h
      exact hcd _ hzc (List.mem_toFinset.1 (hb 1))
  have hBpath : ((P 0).append D₁).IsPath := by
    rw [Walk.isPath_append']
    refine ⟨(hP 0).dropLast, hD₁, ?_⟩
    rw [List.disjoint_left]
    intro z hzP hzD
    have hzP' : z ∈ (P 0).support := List.mem_of_mem_dropLast hzP
    have hzd := hD₁d z hzD
    rcases hPint 0 z hzP' with ⟨-, hnd⟩ | h | h
    · exact hnd (List.mem_toFinset.2 hzd)
    · subst h
      exact hcd _ (List.mem_toFinset.1 (ha 0)) hzd
    · -- `z = b 0` is the end of `P 0`, not in its dropLast
      have hnd := (hP 0).support_nodup
      rw [← Walk.dropLast_support_concat (P 0), List.nodup_append'] at hnd
      exact hnd.2.2 hzP (by simp [h])
  have hcycle : ((C₁.append (P 1)).append ((P 0).append D₁).reverse).IsCycle :=
    isCycle_append_reverse_of_inter hApath hBpath hAB (by
      rw [Walk.length_append, Walk.length_append]
      have hC1 : 1 ≤ C₁.length :=
        Nat.pos_of_ne_zero fun h ↦ ha01 (Walk.eq_of_length_eq_zero h)
      have hD1 : 1 ≤ D₁.length :=
        Nat.pos_of_ne_zero fun h ↦ hb01 (Walk.eq_of_length_eq_zero h)
      have hP1 : 1 ≤ (P 1).length :=
        Nat.pos_of_ne_zero fun h ↦
          hcd _ (Walk.eq_of_length_eq_zero h ▸ List.mem_toFinset.1 (ha 1))
            (List.mem_toFinset.1 (hb 1))
      omega)
  have hle := hmax _ _ hcycle
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse, Walk.length_append] at hle
  have hP0 : 1 ≤ (P 0).length := by
    by_contra h
    have := Walk.eq_of_length_eq_zero (show (P 0).length = 0 by omega)
    exact hcd _ (this ▸ List.mem_toFinset.1 (ha 0)) (List.mem_toFinset.1 (hb 0))
  have hP1 : 1 ≤ (P 1).length := by
    by_contra h
    have := Walk.eq_of_length_eq_zero (show (P 1).length = 0 by omega)
    exact hcd _ (this ▸ List.mem_toFinset.1 (ha 1)) (List.mem_toFinset.1 (hb 1))
  have hdle := hmax' _ _ hc
  have hcle := hmax _ _ hd
  omega





/-- If two cycles meet in exactly one vertex `x`, and the graph stays connected after deleting
`x`, then there is a path from a vertex of the first cycle other than `x` to a vertex of the
second other than `x` that avoids `x` and meets the two cycles only at its ends. -/
theorem exists_bridge_of_inter_eq_singleton [Finite V]
    (hG : G.IsVertexConnected 2) {x : V} {c d : G.Walk x x} (hc : c.IsCycle) (hd : d.IsCycle)
    :
    ∃ (y z : V) (p : G.Walk y z), p.IsPath ∧ y ∈ c.support ∧ y ≠ x ∧ z ∈ d.support ∧ z ≠ x ∧
      (∀ w ∈ p.support, w ≠ x) ∧
      (∀ w ∈ p.support, w ∈ c.support → w = y) ∧ (∀ w ∈ p.support, w ∈ d.support → w = z) := by
  classical
  -- a vertex of `c` other than `x`, and one of `d`
  obtain ⟨y₀, hy₀, hy₀x⟩ : ∃ y ∈ c.support, y ≠ x := by
    by_contra h
    push Not at h
    have hsub : c.support.toFinset ⊆ {x} := fun y hy ↦ by
      simp only [mem_singleton]
      exact h y (List.mem_toFinset.1 hy)
    have := card_le_card hsub
    rw [IsCycle.card_support_toFinset hc, card_singleton] at this
    have := hc.three_le_length
    omega
  obtain ⟨z₀, hz₀, hz₀x⟩ : ∃ z ∈ d.support, z ≠ x := by
    by_contra h
    push Not at h
    have hsub : d.support.toFinset ⊆ {x} := fun y hy ↦ by
      simp only [mem_singleton]
      exact h y (List.mem_toFinset.1 hy)
    have := card_le_card hsub
    rw [IsCycle.card_support_toFinset hd, card_singleton] at this
    have := hd.three_le_length
    omega
  obtain ⟨q, hq⟩ := isVertexReachable_iff_exists_walk.1 (hG.isVertexReachable y₀ z₀)
    (s := ({x} : Set V)) (by simp) (by simpa using hy₀x) (by simpa using hz₀x)
  -- choose a shortest walk from `c \ {x}` to `d \ {x}` avoiding `x`
  let S : Finset ℕ := (Finset.range (q.length + 1)).filter fun n ↦
    ∃ (y z : V) (p : G.Walk y z), y ∈ c.support ∧ y ≠ x ∧ z ∈ d.support ∧ z ≠ x ∧
      (∀ w ∈ p.support, w ≠ x) ∧ p.length = n
  have hS : S.Nonempty := ⟨q.length, by
    simp only [S, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_self _, y₀, z₀, q, hy₀, hy₀x, hz₀, hz₀x,
      fun w hw ↦ by simpa using hq w hw, rfl⟩⟩
  obtain ⟨n, hn, hmin⟩ := S.exists_min_image id hS
  simp only [S, mem_filter, mem_range] at hn
  obtain ⟨-, y, z, p, hy, hyx, hz, hzx, hpx, rfl⟩ := hn
  have hshort : ∀ (y' z' : V) (p' : G.Walk y' z'), y' ∈ c.support → y' ≠ x →
      z' ∈ d.support → z' ≠ x → (∀ w ∈ p'.support, w ≠ x) → p.length ≤ p'.length := by
    intro y' z' p' hy' hy'x hz' hz'x hp'x
    by_cases hle : p'.length ≤ q.length
    · have : p'.length ∈ S := by
        simp only [S, mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le hle, y', z', p', hy', hy'x, hz', hz'x, hp'x, rfl⟩
      exact hmin _ this
    · have hqS : q.length ∈ S := by
        simp only [S, mem_filter, mem_range]
        exact ⟨Nat.lt_succ_self _, y₀, z₀, q, hy₀, hy₀x, hz₀, hz₀x,
          fun w hw ↦ by simpa using hq w hw, rfl⟩
      have h1 := hmin _ hqS
      simp only [id] at h1
      omega
  have hpath : p.IsPath := by
    have hle := hshort y z p.bypass hy hyx hz hzx
      (fun w hw ↦ hpx w (Walk.support_bypass_subset_support p hw))
    have heq : p.bypass = p := (Walk.length_le_bypass_length_iff p).1 hle
    exact heq ▸ p.bypass_isPath
  refine ⟨y, z, p, hpath, hy, hyx, hz, hzx, hpx, ?_, ?_⟩
  · -- if `p` meets `c` again, drop the initial segment
    intro w hw hwc
    by_contra hwy
    have hwx : w ≠ x := hpx w hw
    have hle := hshort w z (p.dropUntil w hw) hwc hwx hz hzx
      (fun w' hw' ↦ hpx w' (Walk.support_dropUntil_subset_support p hw hw'))
    have hlt : (p.dropUntil w hw).length < p.length :=
      Walk.length_dropUntil_lt_length hw (fun h ↦ hwy h)
    omega
  · intro w hw hwd
    by_contra hwz
    have hwx : w ≠ x := hpx w hw
    have hle := hshort y w (p.takeUntil w hw) hy hyx hwd hwx
      (fun w' hw' ↦ hpx w' (Walk.support_takeUntil_subset_support p hw hw'))
    have hlt : (p.takeUntil w hw).length < p.length :=
      Walk.length_takeUntil_lt_length hw hwz
    omega


/-- Two longest cycles in a `2`-vertex-connected graph cannot meet in exactly one vertex. -/
theorem not_inter_eq_singleton_of_longest_cycles [Finite V]
    (hG : G.IsVertexConnected 2) {x : V} {c d : G.Walk x x} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length)
    (hinter : ∀ z ∈ c.support, z ∈ d.support → z = x) : False := by
  classical
  obtain ⟨y, z, p, hp, hy, hyx, hz, hzx, hpx, hpc, hpd⟩ :=
    exists_bridge_of_inter_eq_singleton hG hc hd
  -- two paths from `x` to `z`: through `y` and `p`, and back along `d`
  let U₁ := (c.takeUntil y hy).append p
  let U₂ := (d.dropUntil z hz).reverse
  let W₁ := ((c.dropUntil y hy).reverse).append p
  let W₂ := d.takeUntil z hz
  have hU₁ : U₁.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hc.isPath_takeUntil hy, hp.tail, ?_⟩
    rw [List.disjoint_left]
    intro w hw hw'
    have hwp : w ∈ p.support := List.mem_of_mem_tail hw'
    have hwc : w ∈ c.support := support_takeUntil_subset c hy hw
    have := hpc w hwp hwc
    subst this
    -- `y` is the end of `takeUntil`, not in the tail of `p`: it is the start of `p`, excluded
    have hnd := hp.support_nodup
    rw [← Walk.cons_tail_support p] at hnd
    exact (List.nodup_cons.1 hnd).1 hw'
  have hU₂ : U₂.IsPath := (Walk.isPath_reverse_iff _).2 (IsCycle.isPath_dropUntil hd hz hzx.symm)
  have hW₁ : W₁.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨(Walk.isPath_reverse_iff _).2 (IsCycle.isPath_dropUntil hc hy hyx.symm), hp.tail, ?_⟩
    rw [List.disjoint_left]
    intro w hw hw'
    have hwp : w ∈ p.support := List.mem_of_mem_tail hw'
    rw [Walk.support_reverse, List.mem_reverse] at hw
    have hwc : w ∈ c.support := support_dropUntil_subset c hy hw
    have := hpc w hwp hwc
    subst this
    have hnd := hp.support_nodup
    rw [← Walk.cons_tail_support p] at hnd
    exact (List.nodup_cons.1 hnd).1 hw'
  have hW₂ : W₂.IsPath := hd.isPath_takeUntil hz
  have hintU : ∀ w ∈ U₁.support, w ∈ U₂.support → w = x ∨ w = z := by
    intro w hw1 hw2
    rw [Walk.mem_support_append_iff] at hw1
    rw [Walk.support_reverse, List.mem_reverse] at hw2
    have hwd : w ∈ d.support := support_dropUntil_subset d hz hw2
    rcases hw1 with hwc | hwp
    · have hwc' : w ∈ c.support := support_takeUntil_subset c hy hwc
      exact .inl (hinter w hwc' hwd)
    · by_cases hwz : w = z
      · exact .inr hwz
      · -- `w` on `p`, on `d`, so `w = z`
        exact (hwz (hpd w hwp hwd)).elim
  have hintW : ∀ w ∈ W₁.support, w ∈ W₂.support → w = x ∨ w = z := by
    intro w hw1 hw2
    rw [Walk.mem_support_append_iff] at hw1
    have hwd : w ∈ d.support := support_takeUntil_subset d hz hw2
    rcases hw1 with hwc | hwp
    · rw [Walk.support_reverse, List.mem_reverse] at hwc
      have hwc' : w ∈ c.support := support_dropUntil_subset c hy hwc
      exact .inl (hinter w hwc' hwd)
    · by_cases hwz : w = z
      · exact .inr hwz
      · exact (hwz (hpd w hwp hwd)).elim
  have hp1 : 1 ≤ p.length :=
    Nat.pos_of_ne_zero fun h ↦ hyx (hinter y hy ((Walk.eq_of_length_eq_zero h) ▸ hz))
  have hcycU : (U₁.append U₂.reverse).IsCycle := by
    refine isCycle_append_reverse_of_inter hU₁ hU₂ hintU ?_
    simp only [U₁, U₂, Walk.length_append, Walk.length_reverse]
    have h1 : 1 ≤ (c.takeUntil y hy).length :=
      Nat.pos_of_ne_zero fun h ↦ hyx (Walk.eq_of_length_eq_zero h).symm
    have h2 : 1 ≤ (d.dropUntil z hz).length :=
      Nat.pos_of_ne_zero fun h ↦ hzx (Walk.eq_of_length_eq_zero h)
    omega
  have hcycW : (W₁.append W₂.reverse).IsCycle := by
    refine isCycle_append_reverse_of_inter hW₁ hW₂ hintW ?_
    simp only [W₁, W₂, Walk.length_append, Walk.length_reverse]
    have h1 : 1 ≤ (c.dropUntil y hy).length :=
      Nat.pos_of_ne_zero fun h ↦ hyx (Walk.eq_of_length_eq_zero h)
    have h2 : 1 ≤ (d.takeUntil z hz).length :=
      Nat.pos_of_ne_zero fun h ↦ hzx (Walk.eq_of_length_eq_zero h).symm
    omega
  have hleU := hmax _ _ hcycU
  have hleW := hmax' _ _ hcycW
  simp only [U₁, U₂, W₁, W₂, Walk.length_append, Walk.length_reverse] at hleU hleW
  have hcs := length_takeUntil_add_length_dropUntil c hy
  have hds := length_takeUntil_add_length_dropUntil d hz
  omega


/-! ### Longest cycles in three-connected graphs -/

/-- If two longest cycles meet exactly in the endpoints of arcs `P`, `Q` of the first and `R`,
`S` of the second, then all four arcs have the same length. -/
theorem length_eq_of_longest_cycles_inter_two {u v : V} {P Q R S : G.Walk u v}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath) (hS : S.IsPath)
    (hPQ : ∀ x ∈ P.support, x ∈ Q.support → x = u ∨ x = v)
    (hRS : ∀ x ∈ R.support, x ∈ S.support → x = u ∨ x = v)
    (hPR : ∀ x ∈ P.support, x ∈ R.support → x = u ∨ x = v)
    (hPS : ∀ x ∈ P.support, x ∈ S.support → x = u ∨ x = v)
    (hQR : ∀ x ∈ Q.support, x ∈ R.support → x = u ∨ x = v)
    (hQS : ∀ x ∈ Q.support, x ∈ S.support → x = u ∨ x = v)
    (hPQlen : 3 ≤ P.length + Q.length)
    {L : ℕ} (hL : P.length + Q.length = L) (hL' : R.length + S.length = L)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ L) :
    P.length = Q.length ∧ P.length = R.length ∧ P.length = S.length := by
  have huv : u ≠ v := by
    rintro rfl
    have h1 : P.length = 0 := (Walk.isPath_iff_nil.1 hP).length_eq_zero
    have h2 : Q.length = 0 := (Walk.isPath_iff_nil.1 hQ).length_eq_zero
    omega
  have hpos : ∀ {a b : V} (T : G.Walk a b), a ≠ b → 1 ≤ T.length := fun T h ↦
    Nat.pos_of_ne_zero fun h0 ↦ h (Walk.eq_of_length_eq_zero h0)
  -- each mixed pair gives a cycle, unless both arcs are the edge `uv`, in which case they have
  -- the same length anyway
  have hpair : ∀ {A B : G.Walk u v}, A.IsPath → B.IsPath →
      (∀ x ∈ A.support, x ∈ B.support → x = u ∨ x = v) → A.length + B.length ≤ L := by
    intro A B hA hB hint
    by_cases h3 : 3 ≤ A.length + B.length
    · have := hmax _ _ (isCycle_append_reverse_of_inter hA hB hint h3)
      simpa only [Walk.length_append, Walk.length_reverse] using this
    · have := hpos A huv
      have := hpos B huv
      omega
  have cPR := hpair hP hR hPR
  have cPS := hpair hP hS hPS
  have cQR := hpair hQ hR hQR
  have cQS := hpair hQ hS hQS
  omega


/-- A vertex in the interior of an arc from `u` to `v` is neither `u` nor `v`. -/
theorem ne_endpoints_of_mem_interior {u v x : V} {P : G.Walk u v} (hx : x ∈ P.interior) :
    x ≠ u ∧ x ≠ v := ⟨(Walk.mem_interior.1 hx).2.1, (Walk.mem_interior.1 hx).2.2⟩


/-- An arc of length at least two has an interior vertex. -/
theorem exists_mem_interior_of_two_le_length {u v : V} {P : G.Walk u v} (hP : P.IsPath)
    (h : 2 ≤ P.length) : ∃ x, x ∈ P.interior := by
  obtain ⟨x, hx, hxu, hxv⟩ := exists_mem_support_ne_ne_of_two_le_length hP h
  exact ⟨x, Walk.mem_interior.2 ⟨hx, hxu, hxv⟩⟩


/-- If `G - {u, v}` is connected and `A`, `B` are nonempty sets of vertices other than `u` and
`v`, there is a path from `A` to `B` avoiding `u` and `v` whose internal vertices lie in neither
`A` nor `B`, provided `A` and `B` are disjoint. -/
theorem exists_bridge_between_sets [Finite V] (hG : G.IsVertexConnected 3)
    {u v : V} (huv : u ≠ v) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAu : u ∉ A) (hAv : v ∉ A) (hBu : u ∉ B) (hBv : v ∉ B) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ x ∈ A ∧ y ∈ B ∧
      (∀ w ∈ p.support, w ≠ u ∧ w ≠ v) ∧
      (∀ w ∈ p.support, w ∈ A → w = x) ∧ (∀ w ∈ p.support, w ∈ B → w = y) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  have hdel : ({u, v} : Set V).encard < 3 := by
    rw [Set.encard_pair huv]
    exact_mod_cast (by decide : (2 : ℕ) < 3)
  obtain ⟨q, hq⟩ := isVertexReachable_iff_exists_walk.1 (hG.isVertexReachable x₀ y₀)
    (s := ({u, v} : Set V)) hdel (by simp [show x₀ ≠ u from fun h ↦ hAu (h ▸ hx₀),
      show x₀ ≠ v from fun h ↦ hAv (h ▸ hx₀)])
    (by simp [show y₀ ≠ u from fun h ↦ hBu (h ▸ hy₀), show y₀ ≠ v from fun h ↦ hBv (h ▸ hy₀)])
  let S : Finset ℕ := (Finset.range (q.length + 1)).filter fun n ↦
    ∃ (x y : V) (p : G.Walk x y), x ∈ A ∧ y ∈ B ∧ (∀ w ∈ p.support, w ≠ u ∧ w ≠ v) ∧
      p.length = n
  have hS : S.Nonempty := ⟨q.length, by
    simp only [S, mem_filter, mem_range]
    refine ⟨Nat.lt_succ_self _, x₀, y₀, q, hx₀, hy₀, fun w hw ↦ ?_, rfl⟩
    have := hq w hw
    simpa using this⟩
  obtain ⟨n, hn, hmin⟩ := S.exists_min_image id hS
  simp only [S, mem_filter, mem_range] at hn
  obtain ⟨-, x, y, p, hx, hy, hp, rfl⟩ := hn
  have hshort : ∀ (x' y' : V) (p' : G.Walk x' y'), x' ∈ A → y' ∈ B →
      (∀ w ∈ p'.support, w ≠ u ∧ w ≠ v) → p.length ≤ p'.length := by
    intro x' y' p' hx' hy' hp'
    by_cases hle : p'.length ≤ q.length
    · exact hmin _ (by
        simp only [S, mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le hle, x', y', p', hx', hy', hp', rfl⟩)
    · have hqS : q.length ∈ S := by
        simp only [S, mem_filter, mem_range]
        refine ⟨Nat.lt_succ_self _, x₀, y₀, q, hx₀, hy₀, fun w hw ↦ ?_, rfl⟩
        have := hq w hw
        simpa using this
      have := hmin _ hqS
      simp only [id] at this
      omega
  have hpath : p.IsPath := by
    have hle := hshort x y p.bypass hx hy
      (fun w hw ↦ hp w (Walk.support_bypass_subset_support p hw))
    have heq : p.bypass = p := (Walk.length_le_bypass_length_iff p).1 hle
    exact heq ▸ p.bypass_isPath
  refine ⟨x, y, p, hpath, hx, hy, hp, ?_, ?_⟩
  · intro w hw hwA
    by_contra hwx
    have hle := hshort w y (p.dropUntil w hw) hwA hy
      (fun w' hw' ↦ hp w' (Walk.support_dropUntil_subset_support p hw hw'))
    have := Walk.length_dropUntil_lt_length hw (fun h ↦ hwx h)
    omega
  · intro w hw hwB
    by_contra hwy
    have hle := hshort x w (p.takeUntil w hw) hx hwB
      (fun w' hw' ↦ hp w' (Walk.support_takeUntil_subset_support p hw hw'))
    have := Walk.length_takeUntil_lt_length hw hwy
    omega



/-- Two paths meeting only at their common endpoint concatenate to a path. -/
theorem isPath_append_of_inter {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (h : ∀ w ∈ p.support, w ∈ q.support → w = b) :
    (p.append q).IsPath := by
  classical
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  rw [List.disjoint_left]
  intro w hw hw'
  have hwq : w ∈ q.support := List.mem_of_mem_tail hw'
  have := h w hw hwq
  subst this
  have hnd := hq.support_nodup
  rw [← Walk.cons_tail_support q] at hnd
  exact (List.nodup_cons.1 hnd).1 hw'



/-- A vertex of the arc of a path before an interior vertex `x` is not the end of the path. -/
theorem end_notMem_support_takeUntil [DecidableEq V] {a b x : V} {P : G.Walk a b}
    (hP : P.IsPath) (hx : x ∈ P.support) (hxb : x ≠ b) : b ∉ (P.takeUntil x hx).support := by
  intro hb
  have h1 := Walk.length_takeUntil_lt_length hx hxb
  rw [Walk.mem_support_iff_exists_getVert] at hb
  obtain ⟨i, hi, hile⟩ := hb
  rw [Walk.getVert_takeUntil hx hile] at hi
  have := hP.getVert_injOn (by simp; omega) (by simp) (hi.trans (Walk.getVert_length P).symm)
  omega

/-- A vertex of the arc of a path after an interior vertex `x` is not the start of the path. -/
theorem start_notMem_support_dropUntil [DecidableEq V] {a b x : V} {P : G.Walk a b}
    (hP : P.IsPath) (hx : x ∈ P.support) (hxa : x ≠ a) : a ∉ (P.dropUntil x hx).support := by
  intro ha
  rw [Walk.mem_support_iff_exists_getVert] at ha
  obtain ⟨i, hi, hile⟩ := ha
  rw [Walk.dropUntil_eq_drop, Walk.getVert_copy, Walk.drop_getVert] at hi
  have h0 : P.getVert 0 = a := by simp
  have hlt : P.support.idxOf x ≤ P.length := by
    have := List.idxOf_lt_length_of_mem hx
    rw [Walk.length_support] at this
    omega
  have hb : List.idxOf x P.support + i ≤ P.length := by
    have hd := Walk.length_dropUntil P hx
    omega
  have hinj := hP.getVert_injOn
    (show List.idxOf x P.support + i ∈ Set.Iic P.length from hb)
    (show 0 ∈ Set.Iic P.length by simp) (hi.trans h0.symm)
  have hpos : 0 < P.support.idxOf x := by
    rcases Nat.eq_zero_or_pos (P.support.idxOf x) with h | h
    · exfalso
      apply hxa
      have hg := P.getVert_support_idxOf hx
      rw [h] at hg
      rw [← h0]
      exact hg.symm
    · exact h
  omega


/-- A bridge avoiding `u` and `v` between the interiors of the two arcs of one of two longest
cycles meeting exactly in `u` and `v` gives a longer cycle. -/
theorem false_of_bridge_same_cycle {u v x y : V}
    {P Q R S : G.Walk u v} {p : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath) (hS : S.IsPath) (hp : p.IsPath)
    (hx : x ∈ P.interior) (hy : y ∈ Q.interior)
    (hPQ : ∀ w ∈ P.support, w ∈ Q.support → w = u ∨ w = v)
    (hPS : ∀ w ∈ P.support, w ∈ S.support → w = u ∨ w = v)
    (hQS : ∀ w ∈ Q.support, w ∈ S.support → w = u ∨ w = v)
    (hPR : ∀ w ∈ P.support, w ∈ R.support → w = u ∨ w = v)
    (hQR : ∀ w ∈ Q.support, w ∈ R.support → w = u ∨ w = v)
    (hpclean : ∀ w ∈ p.support,
      w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support ∨ w ∈ S.support → w = x ∨ w = y)
    (hpuv : ∀ w ∈ p.support, w ≠ u ∧ w ≠ v)
    {L : ℕ} (hSlen : 1 ≤ S.length) (hL : P.length + Q.length = L)
    (hL' : R.length + S.length = L)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ L) : False := by
  classical
  have hxP : x ∈ P.support := (Walk.mem_interior.1 hx).1
  have hyQ : y ∈ Q.support := (Walk.mem_interior.1 hy).1
  obtain ⟨hxu, hxv⟩ := ne_endpoints_of_mem_interior hx
  obtain ⟨hyu, hyv⟩ := ne_endpoints_of_mem_interior hy
  have hxQ : x ∉ Q.support := fun h ↦ (hPQ x hxP h).elim hxu hxv
  have hxS : x ∉ S.support := fun h ↦ (hPS x hxP h).elim hxu hxv
  have hyP : y ∉ P.support := fun h ↦ (hPQ y h hyQ).elim hyu hyv
  have hyS : y ∉ S.support := fun h ↦ (hQS y hyQ h).elim hyu hyv
  have huP : u ∉ (P.dropUntil x hxP).support := start_notMem_support_dropUntil hP hxP hxu
  have hvQ : v ∉ (Q.takeUntil y hyQ).support := end_notMem_support_takeUntil hQ hyQ hyv
  have hvP : v ∉ (P.takeUntil x hxP).support := end_notMem_support_takeUntil hP hxP hxv
  have huQ : u ∉ (Q.dropUntil y hyQ).support := start_notMem_support_dropUntil hQ hyQ hyu
  let A := (P.dropUntil x hxP).append S.reverse
  have hA : A.IsPath := by
    refine isPath_append_of_inter (hP.dropUntil hxP) ((Walk.isPath_reverse_iff _).2 hS) ?_
    intro w hw hw'
    rw [Walk.support_reverse, List.mem_reverse] at hw'
    have hwP := support_dropUntil_subset P hxP hw
    rcases hPS w hwP hw' with h | h
    · exact (huP (h ▸ hw)).elim
    · exact h
  let Z := A.append (Q.takeUntil y hyQ)
  have hZ : Z.IsPath := by
    refine isPath_append_of_inter hA (hQ.takeUntil hyQ) ?_
    intro w hw hw'
    have hwQ := support_takeUntil_subset Q hyQ hw'
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · have hwP := support_dropUntil_subset P hxP hw
      rcases hPQ w hwP hwQ with h | h
      · exact h
      · exact (hvQ (h ▸ hw')).elim
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      rcases hQS w hwQ hw with h | h
      · exact h
      · exact (hvQ (h ▸ hw')).elim
  have hint : ∀ w ∈ Z.support, w ∈ p.support → w = x ∨ w = y := by
    intro w hw hwp
    apply hpclean w hwp
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · rw [Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · exact .inl (support_dropUntil_subset P hxP hw)
      · rw [Walk.support_reverse, List.mem_reverse] at hw
        exact .inr (.inr (.inr hw))
    · exact .inr (.inl (support_takeUntil_subset Q hyQ hw))
  have hp1 : 1 ≤ p.length := by
    refine Nat.pos_of_ne_zero fun h ↦ hxQ ?_
    rw [Walk.eq_of_length_eq_zero h]
    exact hyQ
  have hdP : 1 ≤ (P.dropUntil x hxP).length :=
    Nat.pos_of_ne_zero fun h ↦ hxv (Walk.eq_of_length_eq_zero h)
  have htQ : 1 ≤ (Q.takeUntil y hyQ).length :=
    Nat.pos_of_ne_zero fun h ↦ hyu (Walk.eq_of_length_eq_zero h).symm
  have hcyc : (Z.append p.reverse).IsCycle := by
    refine isCycle_append_reverse_of_inter hZ hp (fun w hw hw' ↦ hint w hw hw') ?_
    have e1 : Z.length = (P.dropUntil x hxP).length + S.length + (Q.takeUntil y hyQ).length := by
      simp only [Z, A, Walk.length_append, Walk.length_reverse]
    rw [e1]
    omega
  have hle1 := hmax _ _ hcyc
  -- the complementary cycle through `R`
  let B := (P.takeUntil x hxP).reverse.append R
  have hB : B.IsPath := by
    refine isPath_append_of_inter ((Walk.isPath_reverse_iff _).2 (hP.takeUntil hxP)) hR ?_
    intro w hw hw'
    rw [Walk.support_reverse, List.mem_reverse] at hw
    have hwP := support_takeUntil_subset P hxP hw
    rcases hPR w hwP hw' with h | h
    · exact h
    · exact (hvP (h ▸ hw)).elim
  let W := B.append (Q.dropUntil y hyQ).reverse
  have hW : W.IsPath := by
    refine isPath_append_of_inter hB ((Walk.isPath_reverse_iff _).2 (hQ.dropUntil hyQ)) ?_
    intro w hw hw'
    rw [Walk.support_reverse, List.mem_reverse] at hw'
    have hwQ := support_dropUntil_subset Q hyQ hw'
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      have hwP := support_takeUntil_subset P hxP hw
      rcases hPQ w hwP hwQ with h | h
      · exact (huQ (h ▸ hw')).elim
      · exact h
    · rcases hQR w hwQ hw with h | h
      · exact (huQ (h ▸ hw')).elim
      · exact h
  have hintW : ∀ w ∈ W.support, w ∈ p.support → w = x ∨ w = y := by
    intro w hw hwp
    apply hpclean w hwp
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · rw [Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · rw [Walk.support_reverse, List.mem_reverse] at hw
        exact .inl (support_takeUntil_subset P hxP hw)
      · exact .inr (.inr (.inl hw))
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      exact .inr (.inl (support_dropUntil_subset Q hyQ hw))
  have htP : 1 ≤ (P.takeUntil x hxP).length :=
    Nat.pos_of_ne_zero fun h ↦ hxu (Walk.eq_of_length_eq_zero h).symm
  have hdQ : 1 ≤ (Q.dropUntil y hyQ).length :=
    Nat.pos_of_ne_zero fun h ↦ hyv (Walk.eq_of_length_eq_zero h)
  have hcycW : (W.append p.reverse).IsCycle := by
    refine isCycle_append_reverse_of_inter hW hp (fun w hw hw' ↦ hintW w hw hw') ?_
    have e1 : W.length = (P.takeUntil x hxP).length + R.length + (Q.dropUntil y hyQ).length := by
      simp only [W, B, Walk.length_append, Walk.length_reverse]
    rw [e1]
    omega
  have hle2 := hmax _ _ hcycW
  have e1 : (Z.append p.reverse).length =
      (P.dropUntil x hxP).length + S.length + (Q.takeUntil y hyQ).length + p.length := by
    simp only [Z, A, Walk.length_append, Walk.length_reverse]
  have e2 : (W.append p.reverse).length =
      (P.takeUntil x hxP).length + R.length + (Q.dropUntil y hyQ).length + p.length := by
    simp only [W, B, Walk.length_append, Walk.length_reverse]
  have hsP := length_takeUntil_add_length_dropUntil P hxP
  have hsQ := length_takeUntil_add_length_dropUntil Q hyQ
  omega


/-- A bridge avoiding `u` and `v` from the interior of an arc `P` of one of two longest cycles
meeting exactly in `u` and `v` to the interior of an arc `R` of the other gives a longer cycle. -/
theorem false_of_bridge_other_cycle {u v x y : V}
    {P Q R S : G.Walk u v} {p : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath) (hS : S.IsPath) (hp : p.IsPath)
    (hx : x ∈ P.interior) (hy : y ∈ R.interior)
    (hPQ : ∀ w ∈ P.support, w ∈ Q.support → w = u ∨ w = v)
    (hPR : ∀ w ∈ P.support, w ∈ R.support → w = u ∨ w = v)
    (hPS : ∀ w ∈ P.support, w ∈ S.support → w = u ∨ w = v)
    (hQR : ∀ w ∈ Q.support, w ∈ R.support → w = u ∨ w = v)
    (hQS : ∀ w ∈ Q.support, w ∈ S.support → w = u ∨ w = v)
    (hRS : ∀ w ∈ R.support, w ∈ S.support → w = u ∨ w = v)
    (hpclean : ∀ w ∈ p.support,
      w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support ∨ w ∈ S.support → w = x ∨ w = y)
    (hpuv : ∀ w ∈ p.support, w ≠ u ∧ w ≠ v)
    {L : ℕ} (hQlen : 1 ≤ Q.length) (hSlen : 1 ≤ S.length) (hL : P.length + Q.length = L)
    (hL' : R.length + S.length = L)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ L) : False := by
  classical
  have hxP : x ∈ P.support := (Walk.mem_interior.1 hx).1
  have hyR : y ∈ R.support := (Walk.mem_interior.1 hy).1
  obtain ⟨hxu, hxv⟩ := ne_endpoints_of_mem_interior hx
  obtain ⟨hyu, hyv⟩ := ne_endpoints_of_mem_interior hy
  have huP : u ∉ (P.dropUntil x hxP).support := start_notMem_support_dropUntil hP hxP hxu
  have hvP : v ∉ (P.takeUntil x hxP).support := end_notMem_support_takeUntil hP hxP hxv
  have hvR : v ∉ (R.takeUntil y hyR).support := end_notMem_support_takeUntil hR hyR hyv
  have huR : u ∉ (R.dropUntil y hyR).support := start_notMem_support_dropUntil hR hyR hyu
  -- the cycle `x -P- v -S⁻- u -R- y -p⁻- x`
  let A := (P.dropUntil x hxP).append S.reverse
  have hA : A.IsPath := by
    refine isPath_append_of_inter (hP.dropUntil hxP) ((Walk.isPath_reverse_iff _).2 hS) ?_
    intro w hw hw'
    rw [Walk.support_reverse, List.mem_reverse] at hw'
    have hwP := support_dropUntil_subset P hxP hw
    rcases hPS w hwP hw' with h | h
    · exact (huP (h ▸ hw)).elim
    · exact h
  let Z := A.append (R.takeUntil y hyR)
  have hZ : Z.IsPath := by
    refine isPath_append_of_inter hA (hR.takeUntil hyR) ?_
    intro w hw hw'
    have hwR := support_takeUntil_subset R hyR hw'
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · have hwP := support_dropUntil_subset P hxP hw
      rcases hPR w hwP hwR with h | h
      · exact h
      · exact (hvR (h ▸ hw')).elim
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      rcases hRS w hwR hw with h | h
      · exact h
      · exact (hvR (h ▸ hw')).elim
  have hint : ∀ w ∈ Z.support, w ∈ p.support → w = x ∨ w = y := by
    intro w hw hwp
    apply hpclean w hwp
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · rw [Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · exact .inl (support_dropUntil_subset P hxP hw)
      · rw [Walk.support_reverse, List.mem_reverse] at hw
        exact .inr (.inr (.inr hw))
    · exact .inr (.inr (.inl (support_takeUntil_subset R hyR hw)))
  have hp1 : 1 ≤ p.length := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    have hxy : x = y := Walk.eq_of_length_eq_zero h
    exact (fun h ↦ (hPR x hxP h).elim hxu hxv) (hxy ▸ hyR)
  have hdP : 1 ≤ (P.dropUntil x hxP).length :=
    Nat.pos_of_ne_zero fun h ↦ hxv (Walk.eq_of_length_eq_zero h)
  have htR : 1 ≤ (R.takeUntil y hyR).length :=
    Nat.pos_of_ne_zero fun h ↦ hyu (Walk.eq_of_length_eq_zero h).symm
  have hcyc : (Z.append p.reverse).IsCycle := by
    refine isCycle_append_reverse_of_inter hZ hp (fun w hw hw' ↦ hint w hw hw') ?_
    have e1 : Z.length = (P.dropUntil x hxP).length + S.length + (R.takeUntil y hyR).length := by
      simp only [Z, A, Walk.length_append, Walk.length_reverse]
    rw [e1]
    omega
  have hle1 := hmax _ _ hcyc
  -- the complementary cycle through `Q`
  let B := (P.takeUntil x hxP).reverse.append Q
  have hB : B.IsPath := by
    refine isPath_append_of_inter ((Walk.isPath_reverse_iff _).2 (hP.takeUntil hxP)) hQ ?_
    intro w hw hw'
    rw [Walk.support_reverse, List.mem_reverse] at hw
    have hwP := support_takeUntil_subset P hxP hw
    rcases hPQ w hwP hw' with h | h
    · exact h
    · exact (hvP (h ▸ hw)).elim
  let W := B.append (R.dropUntil y hyR).reverse
  have hW : W.IsPath := by
    refine isPath_append_of_inter hB ((Walk.isPath_reverse_iff _).2 (hR.dropUntil hyR)) ?_
    intro w hw hw'
    rw [Walk.support_reverse, List.mem_reverse] at hw'
    have hwR := support_dropUntil_subset R hyR hw'
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      have hwP := support_takeUntil_subset P hxP hw
      rcases hPR w hwP hwR with h | h
      · exact (huR (h ▸ hw')).elim
      · exact h
    · rcases hQR w hw hwR with h | h
      · exact (huR (h ▸ hw')).elim
      · exact h
  have hintW : ∀ w ∈ W.support, w ∈ p.support → w = x ∨ w = y := by
    intro w hw hwp
    apply hpclean w hwp
    rw [Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw
    · rw [Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · rw [Walk.support_reverse, List.mem_reverse] at hw
        exact .inl (support_takeUntil_subset P hxP hw)
      · exact .inr (.inl hw)
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      exact .inr (.inr (.inl (support_dropUntil_subset R hyR hw)))
  have htP : 1 ≤ (P.takeUntil x hxP).length :=
    Nat.pos_of_ne_zero fun h ↦ hxu (Walk.eq_of_length_eq_zero h).symm
  have hdR : 1 ≤ (R.dropUntil y hyR).length :=
    Nat.pos_of_ne_zero fun h ↦ hyv (Walk.eq_of_length_eq_zero h)
  have hcycW : (W.append p.reverse).IsCycle := by
    refine isCycle_append_reverse_of_inter hW hp (fun w hw hw' ↦ hintW w hw hw') ?_
    have e1 : W.length = (P.takeUntil x hxP).length + Q.length + (R.dropUntil y hyR).length := by
      simp only [W, B, Walk.length_append, Walk.length_reverse]
    rw [e1]
    omega
  have hle2 := hmax _ _ hcycW
  have e1 : (Z.append p.reverse).length =
      (P.dropUntil x hxP).length + S.length + (R.takeUntil y hyR).length + p.length := by
    simp only [Z, A, Walk.length_append, Walk.length_reverse]
  have e2 : (W.append p.reverse).length =
      (P.takeUntil x hxP).length + Q.length + (R.dropUntil y hyR).length + p.length := by
    simp only [W, B, Walk.length_append, Walk.length_reverse]
  have hsP := length_takeUntil_add_length_dropUntil P hxP
  have hsR := length_takeUntil_add_length_dropUntil R hyR
  omega


/-- Version of `exists_bridge_between_sets` that only assumes that any two vertices outside
`{u, v}` are joined by a walk avoiding `u` and `v`. -/
theorem exists_bridge_between_sets_of_forall_exists_walk [Finite V] {u v : V} {A B : Finset V}
    (hconn : ∀ x y : V, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      ∃ q : G.Walk x y, ∀ w ∈ q.support, w ≠ u ∧ w ≠ v)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAu : u ∉ A) (hAv : v ∉ A) (hBu : u ∉ B) (hBv : v ∉ B) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ x ∈ A ∧ y ∈ B ∧
      (∀ w ∈ p.support, w ≠ u ∧ w ≠ v) ∧
      (∀ w ∈ p.support, w ∈ A → w = x) ∧ (∀ w ∈ p.support, w ∈ B → w = y) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  obtain ⟨q, hq⟩ := hconn x₀ y₀ (fun h ↦ hAu (h ▸ hx₀)) (fun h ↦ hAv (h ▸ hx₀))
    (fun h ↦ hBu (h ▸ hy₀)) (fun h ↦ hBv (h ▸ hy₀))
  let S : Finset ℕ := (Finset.range (q.length + 1)).filter fun n ↦
    ∃ (x y : V) (p : G.Walk x y), x ∈ A ∧ y ∈ B ∧ (∀ w ∈ p.support, w ≠ u ∧ w ≠ v) ∧
      p.length = n
  have hS : S.Nonempty := ⟨q.length, by
    simp only [S, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_self _, x₀, y₀, q, hx₀, hy₀, hq, rfl⟩⟩
  obtain ⟨n, hn, hmin⟩ := S.exists_min_image id hS
  simp only [S, mem_filter, mem_range] at hn
  obtain ⟨-, x, y, p, hx, hy, hp, rfl⟩ := hn
  have hshort : ∀ (x' y' : V) (p' : G.Walk x' y'), x' ∈ A → y' ∈ B →
      (∀ w ∈ p'.support, w ≠ u ∧ w ≠ v) → p.length ≤ p'.length := by
    intro x' y' p' hx' hy' hp'
    by_cases hle : p'.length ≤ q.length
    · exact hmin _ (by
        simp only [S, mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le hle, x', y', p', hx', hy', hp', rfl⟩)
    · have hqS : q.length ∈ S := by
        simp only [S, mem_filter, mem_range]
        exact ⟨Nat.lt_succ_self _, x₀, y₀, q, hx₀, hy₀, hq, rfl⟩
      have := hmin _ hqS
      simp only [id] at this
      omega
  have hpath : p.IsPath := by
    have hle := hshort x y p.bypass hx hy
      (fun w hw ↦ hp w (Walk.support_bypass_subset_support p hw))
    have heq : p.bypass = p := (Walk.length_le_bypass_length_iff p).1 hle
    exact heq ▸ p.bypass_isPath
  refine ⟨x, y, p, hpath, hx, hy, hp, ?_, ?_⟩
  · intro w hw hwA
    by_contra hwx
    have hle := hshort w y (p.dropUntil w hw) hwA hy
      (fun w' hw' ↦ hp w' (Walk.support_dropUntil_subset_support p hw hw'))
    have := Walk.length_dropUntil_lt_length hw (fun h ↦ hwx h)
    omega
  · intro w hw hwB
    by_contra hwy
    have hle := hshort x w (p.takeUntil w hw) hx hwB
      (fun w' hw' ↦ hp w' (Walk.support_takeUntil_subset_support p hw hw'))
    have := Walk.length_takeUntil_lt_length hw hwy
    omega

/-- A vertex of an arc in its interior lies on the arc. -/
theorem mem_support_of_mem_interior {u v x : V} {P : G.Walk u v} (hx : x ∈ P.interior) :
    x ∈ P.support := (Walk.mem_interior.1 hx).1

/-- **Two longest cycles meeting in exactly two vertices.** If two longest cycles of a finite
graph meet exactly in two vertices `u` and `v`, then some walk between vertices outside
`{u, v}` cannot avoid both `u` and `v`. -/
theorem exists_forall_walk_mem_of_longest_cycles_inter_two [Finite V]
    {a b u v : V} {c : G.Walk a a} {d : G.Walk b b} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length)
    (hu : u ∈ c.support ∧ u ∈ d.support) (hv : v ∈ c.support ∧ v ∈ d.support) (huv : u ≠ v)
    (hinter : ∀ w ∈ c.support, w ∈ d.support → w = u ∨ w = v) :
    ∃ x y : V, (x ≠ u ∧ x ≠ v) ∧ (y ≠ u ∧ y ≠ v) ∧
      ∀ q : G.Walk x y, ∃ w ∈ q.support, w = u ∨ w = v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  have hconn : ∀ x y : V, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      ∃ q : G.Walk x y, ∀ w ∈ q.support, w ≠ u ∧ w ≠ v := by
    intro x y hxu hxv hyu hyv
    obtain ⟨q, hq⟩ := hcon x y ⟨hxu, hxv⟩ ⟨hyu, hyv⟩
    exact ⟨q, fun w hw ↦ by
      have := hq w hw
      tauto⟩
  obtain ⟨P, Q, hP, hQ, hPQlen, hPc, hQc, _hPQc, hPQ⟩ := IsCycle.exists_two_paths hc hu.1 hv.1 huv
  obtain ⟨R, S, hR, hS, hRSlen, hRd, hSd, _hRSd, hRS⟩ := IsCycle.exists_two_paths hd hu.2 hv.2 huv
  -- the arcs of the two cycles meet only at `u` and `v`
  have hcross : ∀ {X Y : G.Walk u v}, (∀ w ∈ X.support, w ∈ c.support) →
      (∀ w ∈ Y.support, w ∈ d.support) → ∀ w ∈ X.support, w ∈ Y.support → w = u ∨ w = v :=
    fun hX hY w hw hw' ↦ hinter w (hX w hw) (hY w hw')
  have hPR := hcross hPc hRd
  have hPS := hcross hPc hSd
  have hQR := hcross hQc hRd
  have hQS := hcross hQc hSd
  have hcd := hmax _ _ hd
  have hdc := hmax' _ _ hc
  obtain ⟨hPQeq, hPReq, hPSeq⟩ := length_eq_of_longest_cycles_inter_two hP hQ hR hS hPQ hRS hPR
    hPS hQR hQS (by rw [hPQlen]; exact hc.three_le_length) hPQlen (hRSlen.trans (by omega)) hmax
  -- each arc has length at least two, hence an interior vertex
  have hL3 : 3 ≤ c.length := hc.three_le_length
  have harc : ∀ {X : G.Walk u v}, X.length = P.length → 2 ≤ X.length := by
    intro X hX
    omega
  obtain ⟨xP, hxP⟩ := exists_mem_interior_of_two_le_length hP (harc rfl)
  obtain ⟨_xQ, _hxQ⟩ := exists_mem_interior_of_two_le_length hQ (harc hPQeq.symm)
  obtain ⟨yR, hyR⟩ := exists_mem_interior_of_two_le_length hR (harc hPReq.symm)
  obtain ⟨_yS, _hyS⟩ := exists_mem_interior_of_two_le_length hS (harc hPSeq.symm)
  have hQlen : 1 ≤ Q.length := by omega
  have hSlen : 1 ≤ S.length := by omega
  have hL : P.length + Q.length = c.length := hPQlen
  have hL' : R.length + S.length = c.length := by omega
  -- the interiors of the arcs of `c` and of `d`
  let A : Finset V := univ.filter fun w ↦ w ∈ P.interior ∨ w ∈ Q.interior
  let B : Finset V := univ.filter fun w ↦ w ∈ R.interior ∨ w ∈ S.interior
  have hA : A.Nonempty := ⟨xP, by
    simp only [A, mem_filter, mem_univ, true_and]
    exact Or.inl hxP⟩
  have hB : B.Nonempty := ⟨yR, by
    simp only [B, mem_filter, mem_univ, true_and]
    exact Or.inl hyR⟩
  have hnotend : ∀ {X : G.Walk u v} {w : V}, w ∈ X.interior → w ≠ u ∧ w ≠ v :=
    fun h ↦ ne_endpoints_of_mem_interior h
  have hAu : u ∉ A := by
    simp only [A, mem_filter, mem_univ, true_and, not_or]
    exact ⟨fun h ↦ (hnotend h).1 rfl, fun h ↦ (hnotend h).1 rfl⟩
  have hAv : v ∉ A := by
    simp only [A, mem_filter, mem_univ, true_and, not_or]
    exact ⟨fun h ↦ (hnotend h).2 rfl, fun h ↦ (hnotend h).2 rfl⟩
  have hBu : u ∉ B := by
    simp only [B, mem_filter, mem_univ, true_and, not_or]
    exact ⟨fun h ↦ (hnotend h).1 rfl, fun h ↦ (hnotend h).1 rfl⟩
  have hBv : v ∉ B := by
    simp only [B, mem_filter, mem_univ, true_and, not_or]
    exact ⟨fun h ↦ (hnotend h).2 rfl, fun h ↦ (hnotend h).2 rfl⟩
  obtain ⟨x, y, p, hp, hxA, hyB, hpuv, hpA, hpB⟩ :=
    exists_bridge_between_sets_of_forall_exists_walk hconn hA hB hAu hAv hBu hBv
  -- the bridge meets the two cycles only at its ends
  have hpclean : ∀ w ∈ p.support,
      w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support ∨ w ∈ S.support → w = x ∨ w = y := by
    intro w hw hwPQRS
    have hwu : w ≠ u := (hpuv w hw).1
    have hwv : w ≠ v := (hpuv w hw).2
    rcases hwPQRS with h | h | h | h
    · refine Or.inl (hpA w hw ?_)
      exact mem_filter.2 ⟨mem_univ w, Or.inl (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)⟩
    · refine Or.inl (hpA w hw ?_)
      exact mem_filter.2 ⟨mem_univ w, Or.inr (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)⟩
    · refine Or.inr (hpB w hw ?_)
      exact mem_filter.2 ⟨mem_univ w, Or.inl (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)⟩
    · refine Or.inr (hpB w hw ?_)
      exact mem_filter.2 ⟨mem_univ w, Or.inr (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)⟩
  simp only [A, B, mem_filter, mem_univ, true_and] at hxA hyB
  -- case analysis on the arcs containing the ends of the bridge
  rcases hxA with hx | hx <;> rcases hyB with hy | hy
  · exact false_of_bridge_other_cycle hP hQ hR hS hp hx hy hPQ hPR hPS hQR hQS hRS hpclean hpuv
      hQlen hSlen hL hL' hmax
  · exact false_of_bridge_other_cycle hP hQ hS hR hp hx hy hPQ hPS hPR hQS hQR
      (fun w h1 h2 ↦ hRS w h2 h1)
      (fun w hw h ↦ hpclean w hw (by tauto)) hpuv hQlen (by omega) hL (by omega) hmax
  · exact false_of_bridge_other_cycle hQ hP hR hS hp hx hy (fun w h1 h2 ↦ hPQ w h2 h1) hQR hQS
      hPR hPS hRS (fun w hw h ↦ hpclean w hw (by tauto)) hpuv (by omega) hSlen (by omega) hL'
      hmax
  · exact false_of_bridge_other_cycle hQ hP hS hR hp hx hy (fun w h1 h2 ↦ hPQ w h2 h1) hQS hQR
      hPS hPR (fun w h1 h2 ↦ hRS w h2 h1)
      (fun w hw h ↦ hpclean w hw (by tauto)) hpuv (by omega) (by omega) (by omega)
      (by omega) hmax


end SimpleGraph

