/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Longest paths and intersections of longest cycles

This file proves existence of longest paths and longest cycles in finite graphs, shows that an
endpoint of a longest path is not a cut vertex, and establishes intersection bounds for two
longest cycles in a `2`-vertex-connected finite graph, as well as showing that if two longest
cycles meet in exactly two vertices then those two vertices separate the graph.

## Main results

* `SimpleGraph.exists_isPath_forall_length_le`: a nonempty finite graph has a longest path.
* `SimpleGraph.not_isCutVertex_of_forall_length_le`: in a connected graph, the start of a longest
  path is not a cut vertex.
* `SimpleGraph.exists_isCycle_forall_length_le`: a finite graph containing a cycle has a longest
  cycle.
* `SimpleGraph.exists_two_disjoint_paths_of_disjoint_cycles`: any two cycles in a
  `2`-vertex-connected finite graph are joined by two vertex-disjoint paths.
* `SimpleGraph.not_disjoint_of_longest_cycles`: any two longest cycles in a `2`-vertex-connected
  finite graph share at least one vertex.
* `SimpleGraph.not_inter_eq_singleton_of_longest_cycles`: two longest cycles based at `x` in a
  `2`-vertex-connected graph cannot meet only at `x` (combined with
  `not_disjoint_of_longest_cycles`, any two longest cycles in a `2`-vertex-connected finite graph
  share at least two vertices).
* `SimpleGraph.exists_forall_walk_mem_of_longest_cycles_inter_two`: if two longest cycles meet in
  exactly two vertices, those two vertices separate the graph.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Chapter 3, Exercise 19.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Longest paths and longest cycles -/

/-- A nonempty finite graph has a longest path. -/
theorem exists_isPath_forall_length_le [Finite V] [Nonempty V] :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h0 : P 0 := ⟨v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) h0
  refine ⟨u, v, p, hp, fun a b q hq ↦ ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest hq.length_lt_natCard.le ⟨a, b, q, hq, rfl⟩

/-- In a connected graph, the first vertex of a longest path is not a cut vertex. -/
theorem not_isCutVertex_of_forall_length_le (hG : G.Connected) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath)
    (hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    ¬G.IsCutVertex u := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨x, y, hxu, hyu, -, hall⟩
  -- Every neighbour of `u` lies on `p`.
  have hnbr : ∀ z, G.Adj z u → z ∈ p.support := by
    intro z hz
    by_contra hzp
    have hle := hmax z v _ ((Walk.cons_isPath_iff hz p).mpr ⟨hp, hzp⟩)
    rw [Walk.length_cons] at hle
    omega
  by_cases hnil : p.Nil
  · obtain ⟨q, hq⟩ := (hG.preconnected x u).exists_isPath
    have hq' := hmax _ _ q hq
    have hp0 : p.length = 0 := hnil.length_eq_zero
    rw [hp0] at hq'
    exact hxu (Walk.eq_of_length_eq_zero (Nat.le_zero.1 hq'))
  · -- Every vertex other than `u` reaches `v` without passing through `u`.
    have hreach : ∀ z, z ≠ u → ∃ q : G.Walk z v, u ∉ q.support := by
      intro z hzu
      obtain ⟨r, hr⟩ := (hG.preconnected z u).exists_isPath
      have hrnil : ¬r.Nil := Walk.not_nil_of_ne hzu
      have hend : G.Adj r.penultimate u := r.adj_penultimate hrnil
      have hmem : r.penultimate ∈ p.support := hnbr _ hend
      have hpen : r.penultimate ≠ u := hend.ne
      have hu_not : u ∉ r.dropLast.support := by
        intro hu
        have hnd := hr.support_nodup
        rw [← Walk.dropLast_support_concat r, List.nodup_append'] at hnd
        rw [Walk.support_dropLast hrnil] at hu
        exact hnd.2.2 hu (by simp)
      have hu_drop : u ∉ (p.dropUntil r.penultimate hmem).support :=
        hp.start_notMem_support_dropUntil hmem hpen
      refine ⟨r.dropLast.append (p.dropUntil r.penultimate hmem), ?_⟩
      rw [Walk.mem_support_append_iff]
      rintro (h | h)
      · exact hu_not h
      · exact hu_drop h
    obtain ⟨qx, hqx⟩ := hreach x hxu
    obtain ⟨qy, hqy⟩ := hreach y hyu
    have := hall (qx.append qy.reverse)
    rw [Walk.mem_support_append_iff] at this
    rcases this with h | h
    · exact hqx h
    · exact hqy (by simpa using h)

/-- A finite graph with a cycle has a longest cycle. -/
theorem exists_isCycle_forall_length_le [Finite V] (h : ∃ (u : V) (c : G.Walk u u), c.IsCycle) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      ∀ (w : V) (d : G.Walk w w), d.IsCycle → d.length ≤ c.length := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n
  obtain ⟨u₀, c₀, hc₀⟩ := h
  obtain ⟨u, c, hc, hlen⟩ := Nat.findGreatest_spec (P := P) (m := c₀.length)
    hc₀.length_le_natCard ⟨u₀, c₀, hc₀, rfl⟩
  refine ⟨u, c, hc, fun w d hd ↦ ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest hd.length_le_natCard ⟨w, d, hd, rfl⟩

/-! ### Longest cycles in two-connected graphs -/

/-- Any two cycles in a `2`-vertex-connected finite graph are joined by two vertex-disjoint
paths from the first to the second. -/
theorem exists_two_disjoint_paths_of_disjoint_cycles [Finite V]
    (hG : G.IsVertexConnected 2) {u w : V} {c : G.Walk u u} {d : G.Walk w w}
    (hc : c.IsCycle) (hd : d.IsCycle) :
    ∃ (a b : Fin 2 → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ c.support) ∧ (∀ i, b i ∈ d.support) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ x ∈ (P i).support, x ≠ a i → x ≠ b i → x ∉ c.support ∧ x ∉ d.support) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  obtain ⟨a, b, P, ha, hb, hP, hint, hdisj⟩ :=
    (forall_exists_walk_iff_exists_paths c.support.toFinset d.support.toFinset 2).1 fun X hX ↦ by
      obtain ⟨a, ha, haX⟩ := hc.exists_mem_support_notMem
        (hX.trans_le (by have := hc.three_le_length; omega))
      obtain ⟨b, hb, hbX⟩ := hd.exists_mem_support_notMem
        (hX.trans_le (by have := hd.three_le_length; omega))
      obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.1
        (hG.isVertexReachable a b) (s := (X : Set V)) (by
          rw [Set.encard_coe_eq_coe_finsetCard]
          exact_mod_cast hX) (by simpa using haX) (by simpa using hbX)
      exact ⟨a, List.mem_toFinset.2 ha, b, List.mem_toFinset.2 hb, p,
        fun x hx hxX ↦ hp x hx (by simpa using hxX)⟩
  refine ⟨a, b, P, fun i ↦ List.mem_toFinset.1 (ha i), fun i ↦ List.mem_toFinset.1 (hb i), hP,
    fun i x hx hxa hxb ↦ ?_, hdisj⟩
  have := hint i x hx hxa hxb
  simpa only [List.mem_toFinset] using this

/-- Two vertex-disjoint longest cycles cannot exist in a `2`-vertex-connected finite graph: the
two connecting paths and the longer arcs of each cycle give a longer cycle. -/
theorem not_disjoint_of_longest_cycles [Finite V] (hG : G.IsVertexConnected 2)
    {u w : V} {c : G.Walk u u} {d : G.Walk w w} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (z : V) (e : G.Walk z z), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (z : V) (e : G.Walk z z), e.IsCycle → e.length ≤ d.length)
    (hdisj : c.support.Disjoint d.support) : False := by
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
    hc.exists_two_paths (ha 0) (ha 1) ha01
  obtain ⟨D₁, D₂, hD₁, hD₂, hDsum, hD₁d, hD₂d, hDcov, hDint⟩ :=
    hd.exists_two_paths (hb 0) (hb 1) hb01
  -- Choose the longer arc of each cycle.
  wlog hClen : C₂.length ≤ C₁.length generalizing C₁ C₂
  · exact this C₂ C₁ hC₂ hC₁ (by omega) hC₂c hC₁c (fun z hz ↦ (hCcov z hz).symm)
      (fun z h1 h2 ↦ hCint z h2 h1) (by omega)
  wlog hDlen : D₂.length ≤ D₁.length generalizing D₁ D₂
  · exact this D₂ D₁ hD₂ hD₁ (by omega) hD₂d hD₁d (fun z hz ↦ (hDcov z hz).symm)
      (fun z h1 h2 ↦ hDint z h2 h1) (by omega)
  have hcd : ∀ z, z ∈ c.support → z ∈ d.support → False := fun z hz hz' ↦ hdisj hz hz'
  -- Vertices of the connecting paths other than their ends lie on neither cycle.
  have hPint : ∀ i, ∀ z ∈ (P i).support, (z ∉ c.support ∧ z ∉ d.support) ∨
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
    rcases hzA with hzC | hzP1
    · have hzc : z ∈ c.support := hC₁c z hzC
      rcases hzB with hzP0 | hzD
      · rcases hPint 0 z hzP0 with ⟨hnc, -⟩ | h | h
        · exact (hnc hzc).elim
        · exact .inl h
        · subst h; exact (hcd _ hzc (hb 0)).elim
      · exact (hcd z hzc (hD₁d z hzD)).elim
    · rcases hzB with hzP0 | hzD
      · by_cases hzz : z = a 1 ∨ z = b 1
        · rcases hzz with hza | hzb
          · subst hza
            rcases hPint 0 _ hzP0 with ⟨hnc, -⟩ | h | h
            · exact (hnc (ha 1)).elim
            · exact (ha01 h.symm).elim
            · exact (hcd _ (ha 1) (h ▸ hb 0)).elim
          · exact .inr hzb
        · push Not at hzz
          have hznot := hint 1 z hzP1 hzz.1 hzz.2
          by_cases h0 : z = a 0 ∨ z = b 0
          · rcases h0 with rfl | rfl
            · exact .inl rfl
            · exact (hznot.2 (hb 0)).elim
          · push Not at h0
            exact ((hdisjP (by decide)) (a := z) hzP0 hzP1).elim
      · have hzd : z ∈ d.support := hD₁d z hzD
        rcases hPint 1 z hzP1 with ⟨-, hnd⟩ | h | h
        · exact (hnd hzd).elim
        · exact (hcd _ (h ▸ ha 1) hzd).elim
        · exact .inr h
  have hApath : (C₁.append (P 1)).IsPath :=
    hC₁.append_of_inter (hP 1) fun z hzC hzP ↦ by
      have hzc := hC₁c z hzC
      rcases hPint 1 z hzP with ⟨hnc, -⟩ | h | h
      · exact (hnc hzc).elim
      · exact h
      · exact (hcd _ hzc (h ▸ hb 1)).elim
  have hBpath : ((P 0).append D₁).IsPath :=
    (hP 0).append_of_inter hD₁ fun z hzP hzD ↦ by
      have hzd := hD₁d z hzD
      rcases hPint 0 z hzP with ⟨-, hnd⟩ | h | h
      · exact (hnd hzd).elim
      · exact (hcd _ (h ▸ ha 0) hzd).elim
      · exact h
  have hP0 : 1 ≤ (P 0).length :=
    Nat.pos_of_ne_zero fun h ↦ hcd (a 0) (ha 0) ((Walk.eq_of_length_eq_zero h) ▸ hb 0)
  have hP1 : 1 ≤ (P 1).length :=
    Nat.pos_of_ne_zero fun h ↦ hcd (a 1) (ha 1) ((Walk.eq_of_length_eq_zero h) ▸ hb 1)
  have hC1pos : 1 ≤ C₁.length :=
    Nat.pos_of_ne_zero fun h ↦ ha01 (Walk.eq_of_length_eq_zero h)
  have hD1pos : 1 ≤ D₁.length :=
    Nat.pos_of_ne_zero fun h ↦ hb01 (Walk.eq_of_length_eq_zero h)
  have hcycle : ((C₁.append (P 1)).append ((P 0).append D₁).reverse).IsCycle :=
    hApath.isCycle_append_reverse_of_inter hBpath hAB (by
      simp only [Walk.length_append]
      omega)
  have hle1 := hmax _ _ hcycle
  have hle2 := hmax' _ _ hcycle
  simp only [Walk.length_append, Walk.length_reverse] at hle1 hle2
  omega

/-- Two longest cycles based at `x` in a `2`-vertex-connected graph cannot meet only at `x`. -/
theorem not_inter_eq_singleton_of_longest_cycles
    (hG : G.IsVertexConnected 2) {x : V} {c d : G.Walk x x} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length)
    (hinter : ∀ z ∈ c.support, z ∈ d.support → z = x) : False := by
  classical
  have hcx : ∃ y ∈ c.support, y ≠ x := by
    obtain ⟨y, hy, hyx⟩ := hc.exists_mem_support_notMem (X := {x}) (by
      have := hc.three_le_length
      simpa using (by omega : 1 < c.length))
    exact ⟨y, hy, by simpa using hyx⟩
  have hdx : ∃ z ∈ d.support, z ≠ x := by
    obtain ⟨z, hz, hzx⟩ := hd.exists_mem_support_notMem (X := {x}) (by
      have := hd.three_le_length
      simpa using (by omega : 1 < d.length))
    exact ⟨z, hz, by simpa using hzx⟩
  obtain ⟨y₀, hy₀, hy₀x⟩ := hcx
  obtain ⟨z₀, hz₀, hz₀x⟩ := hdx
  obtain ⟨q₀, hq₀⟩ := isVertexReachable_iff_exists_walk.1 (hG.isVertexReachable y₀ z₀)
    (s := {x}) (by simp) (by simpa using hy₀x) (by simpa using hz₀x)
  obtain ⟨y, z, p, hp, ⟨hy, hyx⟩, ⟨hz, hzx⟩, hpx, hpc', hpd'⟩ :=
    exists_isPath_between_sets_avoiding
      (A := {w | w ∈ c.support ∧ w ≠ x}) (B := {w | w ∈ d.support ∧ w ≠ x}) (X := {x})
      ⟨y₀, ⟨hy₀, hy₀x⟩, z₀, ⟨hz₀, hz₀x⟩, q₀, hq₀⟩
  have hpc : ∀ w ∈ p.support, w ∈ c.support → w = y := fun w hw hwc ↦
    hpc' w hw ⟨hwc, by simpa using hpx w hw⟩
  have hpd : ∀ w ∈ p.support, w ∈ d.support → w = z := fun w hw hwd ↦
    hpd' w hw ⟨hwd, by simpa using hpx w hw⟩
  -- Two pairs of paths from `x` to `z`: through `y` and `p`, and back along `d`.
  let U₁ := (c.takeUntil y hy).append p
  let U₂ := (d.dropUntil z hz).reverse
  let W₁ := ((c.dropUntil y hy).reverse).append p
  let W₂ := d.takeUntil z hz
  have hU₁ : U₁.IsPath :=
    (hc.isPath_takeUntil hy).append_of_inter hp fun w hw hwp ↦
      hpc w hwp (Walk.support_takeUntil_subset_support c hy hw)
  have hU₂ : U₂.IsPath := (Walk.isPath_reverse_iff _).2 (hd.isPath_dropUntil hz hzx.symm)
  have hW₁ : W₁.IsPath :=
    ((Walk.isPath_reverse_iff _).2 (hc.isPath_dropUntil hy hyx.symm)).append_of_inter
      hp fun w hw hwp ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact hpc w hwp (Walk.support_dropUntil_subset_support c hy hw)
  have hW₂ : W₂.IsPath := hd.isPath_takeUntil hz
  have hintU : ∀ w ∈ U₁.support, w ∈ U₂.support → w = x ∨ w = z := by
    intro w hw1 hw2
    rw [Walk.mem_support_append_iff] at hw1
    rw [Walk.support_reverse, List.mem_reverse] at hw2
    have hwd : w ∈ d.support := Walk.support_dropUntil_subset_support d hz hw2
    rcases hw1 with hwc | hwp
    · exact .inl (hinter w (Walk.support_takeUntil_subset_support c hy hwc) hwd)
    · exact .inr (hpd w hwp hwd)
  have hintW : ∀ w ∈ W₁.support, w ∈ W₂.support → w = x ∨ w = z := by
    intro w hw1 hw2
    rw [Walk.mem_support_append_iff] at hw1
    have hwd : w ∈ d.support := Walk.support_takeUntil_subset_support d hz hw2
    rcases hw1 with hwc | hwp
    · rw [Walk.support_reverse, List.mem_reverse] at hwc
      exact .inl (hinter w (Walk.support_dropUntil_subset_support c hy hwc) hwd)
    · exact .inr (hpd w hwp hwd)
  have hp1 : 1 ≤ p.length :=
    Nat.pos_of_ne_zero fun h ↦ hyx (hinter y hy ((Walk.eq_of_length_eq_zero h) ▸ hz))
  have hcycU : (U₁.append U₂.reverse).IsCycle := by
    refine hU₁.isCycle_append_reverse_of_inter hU₂ hintU ?_
    simp only [U₁, U₂, Walk.length_append, Walk.length_reverse]
    have h1 : 1 ≤ (c.takeUntil y hy).length :=
      Nat.pos_of_ne_zero fun h ↦ hyx (Walk.eq_of_length_eq_zero h).symm
    have h2 : 1 ≤ (d.dropUntil z hz).length :=
      Nat.pos_of_ne_zero fun h ↦ hzx (Walk.eq_of_length_eq_zero h)
    omega
  have hcycW : (W₁.append W₂.reverse).IsCycle := by
    refine hW₁.isCycle_append_reverse_of_inter hW₂ hintW ?_
    simp only [W₁, W₂, Walk.length_append, Walk.length_reverse]
    have h1 : 1 ≤ (c.dropUntil y hy).length :=
      Nat.pos_of_ne_zero fun h ↦ hyx (Walk.eq_of_length_eq_zero h)
    have h2 : 1 ≤ (d.takeUntil z hz).length :=
      Nat.pos_of_ne_zero fun h ↦ hzx (Walk.eq_of_length_eq_zero h).symm
    omega
  have hleU := hmax _ _ hcycU
  have hleW := hmax' _ _ hcycW
  simp only [U₁, U₂, W₁, W₂, Walk.length_append, Walk.length_reverse] at hleU hleW
  have hcs : (c.takeUntil y hy).length + (c.dropUntil y hy).length = c.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hds : (d.takeUntil z hz).length + (d.dropUntil z hz).length = d.length := by
    rw [← Walk.length_append, Walk.take_spec]
  omega

/-! ### Longest cycles meeting in two vertices -/

/-- If two longest cycles meet exactly in the endpoints of arcs `P`, `Q` of the first and `R`,
`S` of the second, then all four arcs have the same length. -/
private theorem length_eq_of_longest_cycles_inter_two {u v : V} {P Q R S : G.Walk u v}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath) (hS : S.IsPath)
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
  have hpair : ∀ {A B : G.Walk u v}, A.IsPath → B.IsPath →
      (∀ x ∈ A.support, x ∈ B.support → x = u ∨ x = v) → A.length + B.length ≤ L := by
    intro A B hA hB hint
    by_cases h3 : 3 ≤ A.length + B.length
    · have := hmax _ _ (hA.isCycle_append_reverse_of_inter hB hint h3)
      simpa only [Walk.length_append, Walk.length_reverse] using this
    · have := hpos A huv
      have := hpos B huv
      omega
  have cPR := hpair hP hR hPR
  have cPS := hpair hP hS hPS
  have cQR := hpair hQ hR hQR
  have cQS := hpair hQ hS hQS
  omega

/-- Gluing a path `P₁ : x ⇝ v`, the reverse of `S : u ⇝ v`, a path `R₁ : u ⇝ y`, and the
reverse of a bridge `p : x ⇝ y` produces a cycle of length
`P₁.length + S.length + R₁.length + p.length`. -/
private theorem isCycle_of_bridge_arcs {u v x y : V}
    {P₁ : G.Walk x v} {S : G.Walk u v} {R₁ : G.Walk u y} {p : G.Walk x y}
    (hP₁ : P₁.IsPath) (hS : S.IsPath) (hR₁ : R₁.IsPath) (hp : p.IsPath)
    (huP₁ : u ∉ P₁.support) (hvR₁ : v ∉ R₁.support)
    (hP₁S : ∀ w ∈ P₁.support, w ∈ S.support → w = u ∨ w = v)
    (hP₁R₁ : ∀ w ∈ P₁.support, w ∈ R₁.support → w = u ∨ w = v)
    (hSR₁ : ∀ w ∈ S.support, w ∈ R₁.support → w = u ∨ w = v)
    (hpclean : ∀ w ∈ p.support, w ∈ P₁.support ∨ w ∈ S.support ∨ w ∈ R₁.support → w = x ∨ w = y)
    (hP₁len : 1 ≤ P₁.length) (hSlen : 1 ≤ S.length) (hR₁len : 1 ≤ R₁.length) :
    (((P₁.append S.reverse).append R₁).append p.reverse).IsCycle := by
  have hA : (P₁.append S.reverse).IsPath :=
    hP₁.append_of_inter ((Walk.isPath_reverse_iff _).2 hS) fun w hw1 hw2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw2
      exact (hP₁S w hw1 hw2).resolve_left fun h ↦ huP₁ (h ▸ hw1)
  have hZ : ((P₁.append S.reverse).append R₁).IsPath :=
    hA.append_of_inter hR₁ fun w hw1 hw2 ↦ by
      rw [Walk.mem_support_append_iff] at hw1
      rcases hw1 with hwP | hwS
      · exact (hP₁R₁ w hwP hw2).elim (fun h ↦ (huP₁ (h ▸ hwP)).elim)
          (fun h ↦ (hvR₁ (h ▸ hw2)).elim)
      · rw [Walk.support_reverse, List.mem_reverse] at hwS
        exact (hSR₁ w hwS hw2).resolve_right fun h ↦ hvR₁ (h ▸ hw2)
  refine hZ.isCycle_append_reverse_of_inter hp (fun w hwZ hwp ↦ ?_) ?_
  · refine hpclean w hwp ?_
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
      Walk.support_reverse, List.mem_reverse] at hwZ
    tauto
  · simp only [Walk.length_append, Walk.length_reverse]
    omega

/-- A bridge between the interiors of arcs `P` and `R` of two longest cycles of length `L`
meeting only in `u` and `v` yields two cycles whose lengths sum to `2L + 2|p|`, contradicting
maximality. -/
private theorem false_of_bridge_other_cycle {u v x y : V}
    {P Q R S : G.Walk u v} {p : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath) (hS : S.IsPath) (hp : p.IsPath)
    (hx : x ∈ P.interior) (hy : y ∈ R.interior)
    (hPQ : ∀ w ∈ P.support, w ∈ Q.support → w = u ∨ w = v)
    (hPR : ∀ w ∈ P.support, w ∈ R.support → w = u ∨ w = v)
    (hPS : ∀ w ∈ P.support, w ∈ S.support → w = u ∨ w = v)
    (hQR : ∀ w ∈ Q.support, w ∈ R.support → w = u ∨ w = v)
    (hRS : ∀ w ∈ R.support, w ∈ S.support → w = u ∨ w = v)
    (hpclean : ∀ w ∈ p.support,
      w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support ∨ w ∈ S.support → w = x ∨ w = y)
    (hQlen : 1 ≤ Q.length) (hSlen : 1 ≤ S.length)
    {L : ℕ} (hL : P.length + Q.length = L) (hL' : R.length + S.length = L)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ L) : False := by
  classical
  obtain ⟨hxP, hxu, hxv⟩ := Walk.mem_interior.1 hx
  obtain ⟨hyR, hyu, hyv⟩ := Walk.mem_interior.1 hy
  have hp1 : 1 ≤ p.length :=
    Nat.pos_of_ne_zero fun h ↦ by
      have hxy : x = y := Walk.eq_of_length_eq_zero h
      exact (hPR x hxP (hxy ▸ hyR)).elim hxu hxv
  -- Cycle 1: `x --(P.dropUntil x)--> v --(S⁻)--> u --(R.takeUntil y)--> y --(p⁻)--> x`.
  have hcyc1 := isCycle_of_bridge_arcs
    (hP.dropUntil hxP) hS (hR.takeUntil hyR) hp
    (hP.start_notMem_support_dropUntil hxP hxu)
    (Walk.endpoint_notMem_support_takeUntil hR hyR hyv.symm)
    (fun w hw1 hw2 ↦ hPS w (Walk.support_dropUntil_subset_support P hxP hw1) hw2)
    (fun w hw1 hw2 ↦ hPR w (Walk.support_dropUntil_subset_support P hxP hw1)
      (Walk.support_takeUntil_subset_support R hyR hw2))
    (fun w hw1 hw2 ↦ hRS w (Walk.support_takeUntil_subset_support R hyR hw2) hw1)
    (fun w hwp hw ↦ hpclean w hwp <| by
      rcases hw with hw | hw | hw
      · exact .inl (Walk.support_dropUntil_subset_support P hxP hw)
      · exact .inr (.inr (.inr hw))
      · exact .inr (.inr (.inl (Walk.support_takeUntil_subset_support R hyR hw))))
    (Nat.pos_of_ne_zero fun h ↦ hxv (Walk.eq_of_length_eq_zero h))
    hSlen
    (Nat.pos_of_ne_zero fun h ↦ hyu (Walk.eq_of_length_eq_zero h).symm)
  -- Cycle 2: `x --((P.takeUntil x)⁻)--> u --(Q)--> v --((R.dropUntil y)⁻)--> y --(p⁻)--> x`.
  have hcyc2 := isCycle_of_bridge_arcs
    ((Walk.isPath_reverse_iff _).2 (hP.takeUntil hxP))
    ((Walk.isPath_reverse_iff _).2 hQ)
    ((Walk.isPath_reverse_iff _).2 (hR.dropUntil hyR))
    hp
    (by
      rw [Walk.support_reverse, List.mem_reverse]
      exact Walk.endpoint_notMem_support_takeUntil hP hxP hxv.symm)
    (by
      rw [Walk.support_reverse, List.mem_reverse]
      exact hR.start_notMem_support_dropUntil hyR hyu)
    (fun w hw1 hw2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw1 hw2
      exact (hPQ w (Walk.support_takeUntil_subset_support P hxP hw1) hw2).symm)
    (fun w hw1 hw2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw1 hw2
      exact (hPR w (Walk.support_takeUntil_subset_support P hxP hw1)
        (Walk.support_dropUntil_subset_support R hyR hw2)).symm)
    (fun w hw1 hw2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hw1 hw2
      exact (hQR w hw1 (Walk.support_dropUntil_subset_support R hyR hw2)).symm)
    (fun w hwp hw ↦ hpclean w hwp <| by
      rcases hw with hw | hw | hw <;> rw [Walk.support_reverse, List.mem_reverse] at hw
      · exact .inl (Walk.support_takeUntil_subset_support P hxP hw)
      · exact .inr (.inl hw)
      · exact .inr (.inr (.inl (Walk.support_dropUntil_subset_support R hyR hw))))
    (by
      rw [Walk.length_reverse]
      exact Nat.pos_of_ne_zero fun h ↦ hxu (Walk.eq_of_length_eq_zero h).symm)
    (by simpa [Walk.length_reverse] using hQlen)
    (by
      rw [Walk.length_reverse]
      exact Nat.pos_of_ne_zero fun h ↦ hyv (Walk.eq_of_length_eq_zero h))
  have hle1 := hmax _ _ hcyc1
  have hle2 := hmax _ _ hcyc2
  simp only [Walk.length_append, Walk.length_reverse] at hle1 hle2
  have hsP : (P.takeUntil x hxP).length + (P.dropUntil x hxP).length = P.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hsR : (R.takeUntil y hyR).length + (R.dropUntil y hyR).length = R.length := by
    rw [← Walk.length_append, Walk.take_spec]
  omega

/-- **Two longest cycles meeting in exactly two vertices.** If two longest cycles meet exactly in
two vertices `u` and `v`, then some walk between vertices outside `{u, v}` cannot avoid both `u`
and `v`. -/
theorem exists_forall_walk_mem_of_longest_cycles_inter_two
    {a b u v : V} {c : G.Walk a a} {d : G.Walk b b} (hc : c.IsCycle) (hd : d.IsCycle)
    (hmax : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ c.length)
    (hmax' : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length)
    (hu : u ∈ c.support ∧ u ∈ d.support) (hv : v ∈ c.support ∧ v ∈ d.support) (huv : u ≠ v)
    (hinter : ∀ w ∈ c.support, w ∈ d.support → w = u ∨ w = v) :
    ∃ x y : V, (x ≠ u ∧ x ≠ v) ∧ (y ≠ u ∧ y ≠ v) ∧
      ∀ q : G.Walk x y, ∃ w ∈ q.support, w = u ∨ w = v := by
  classical
  by_contra hcon
  push Not at hcon
  have hconn : ∀ x y : V, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      ∃ q : G.Walk x y, ∀ w ∈ q.support, w ∉ ({u, v} : Set V) := by
    intro x y hxu hxv hyu hyv
    obtain ⟨q, hq⟩ := hcon x y ⟨hxu, hxv⟩ ⟨hyu, hyv⟩
    exact ⟨q, fun w hw h ↦ by
      have := hq w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      tauto⟩
  obtain ⟨P, Q, hP, hQ, hPQlen, hPc, hQc, _hPQc, hPQ⟩ := hc.exists_two_paths hu.1 hv.1 huv
  obtain ⟨R, S, hR, hS, hRSlen, hRd, hSd, _hRSd, hRS⟩ := hd.exists_two_paths hu.2 hv.2 huv
  have hcross : ∀ {X Y : G.Walk u v}, (∀ w ∈ X.support, w ∈ c.support) →
      (∀ w ∈ Y.support, w ∈ d.support) → ∀ w ∈ X.support, w ∈ Y.support → w = u ∨ w = v :=
    fun hX hY w hw hw' ↦ hinter w (hX w hw) (hY w hw')
  have hPR := hcross hPc hRd
  have hPS := hcross hPc hSd
  have hQR := hcross hQc hRd
  have hQS := hcross hQc hSd
  have hcd := hmax _ _ hd
  have hdc := hmax' _ _ hc
  obtain ⟨hPQeq, hPReq, _hPSeq⟩ := length_eq_of_longest_cycles_inter_two hP hQ hR hS hPR
    hPS hQR hQS (by rw [hPQlen]; exact hc.three_le_length) hPQlen (hRSlen.trans (by omega)) hmax
  have hL3 : 3 ≤ c.length := hc.three_le_length
  have harc : ∀ {X : G.Walk u v}, X.length = P.length → 2 ≤ X.length := fun hX ↦ by omega
  obtain ⟨xP, hxP, hxPu, hxPv⟩ := hP.exists_mem_support_ne_ne_of_two_le_length (harc rfl)
  obtain ⟨yR, hyR, hyRu, hyRv⟩ := hR.exists_mem_support_ne_ne_of_two_le_length (harc hPReq.symm)
  have hQlen : 1 ≤ Q.length := by omega
  have hSlen : 1 ≤ S.length := by omega
  have hL : P.length + Q.length = c.length := hPQlen
  have hL' : R.length + S.length = c.length := by omega
  let A : Set V := {w | w ∈ P.interior ∨ w ∈ Q.interior}
  let B : Set V := {w | w ∈ R.interior ∨ w ∈ S.interior}
  obtain ⟨q₀, hq₀⟩ := hconn xP yR hxPu hxPv hyRu hyRv
  obtain ⟨x, y, p, hp, hxA, hyB, hpuv, hpA, hpB⟩ :=
    exists_isPath_between_sets_avoiding (A := A) (B := B) (X := {u, v})
      ⟨xP, Or.inl (Walk.mem_interior.2 ⟨hxP, hxPu, hxPv⟩),
       yR, Or.inl (Walk.mem_interior.2 ⟨hyR, hyRu, hyRv⟩), q₀, hq₀⟩
  have hpclean : ∀ w ∈ p.support,
      w ∈ P.support ∨ w ∈ Q.support ∨ w ∈ R.support ∨ w ∈ S.support → w = x ∨ w = y := by
    intro w hw hwPQRS
    have hwu : w ≠ u := fun h ↦ hpuv w hw (by simp [h])
    have hwv : w ≠ v := fun h ↦ hpuv w hw (by simp [h])
    rcases hwPQRS with h | h | h | h
    · exact Or.inl (hpA w hw (Or.inl (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)))
    · exact Or.inl (hpA w hw (Or.inr (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)))
    · exact Or.inr (hpB w hw (Or.inl (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)))
    · exact Or.inr (hpB w hw (Or.inr (Walk.mem_interior.2 ⟨h, hwu, hwv⟩)))
  rcases hxA with hx | hx <;> rcases hyB with hy | hy
  · exact false_of_bridge_other_cycle hP hQ hR hS hp hx hy hPQ hPR hPS hQR hRS hpclean
      hQlen hSlen hL hL' hmax
  · exact false_of_bridge_other_cycle hP hQ hS hR hp hx hy hPQ hPS hPR hQS
      (fun w h1 h2 ↦ hRS w h2 h1)
      (fun w hw h ↦ hpclean w hw (by tauto)) hQlen (by omega) hL (by omega) hmax
  · exact false_of_bridge_other_cycle hQ hP hR hS hp hx hy (fun w h1 h2 ↦ hPQ w h2 h1) hQR hQS
      hPR hRS (fun w hw h ↦ hpclean w hw (by tauto)) (by omega) hSlen (by omega) hL' hmax
  · exact false_of_bridge_other_cycle hQ hP hS hR hp hx hy (fun w h1 h2 ↦ hPQ w h2 h1) hQS hQR
      hPS (fun w h1 h2 ↦ hRS w h2 h1)
      (fun w hw h ↦ hpclean w hw (by tauto)) (by omega) (by omega) (by omega) (by omega) hmax

end SimpleGraph
