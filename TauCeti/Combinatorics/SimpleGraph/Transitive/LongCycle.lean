/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Transitive
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.LongestCycle
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle

/-!
# Long cycles in vertex-transitive graphs

This file proves Babai's theorem on the length of a longest cycle in a connected finite
vertex-transitive graph: on `n ≥ 3` vertices, there is a cycle of length `ℓ` with `3n ≤ ℓ²`.

## Main results

* `SimpleGraph.card_mul_card_le_of_forall_le_card_inter`: double counting for a vertex-transitive
  action on two vertex sets.
* `SimpleGraph.IsVertexTransitive.isVertexConnected_two`: a connected vertex-transitive graph on
  at least three vertices is `2`-vertex-connected.
* `SimpleGraph.IsVertexTransitive.exists_walk_avoiding_pair`: a connected finite
  vertex-transitive graph of degree at least three has no `2`-vertex cut.
* `SimpleGraph.exists_isCycle_three_mul_card_le_length_sq`: Babai's theorem (Godsil–Royle,
  Theorem 3.6.3).

## References

* L. Babai, *Long cycles in vertex-transitive graphs*, J. Graph Theory 3 (1979), 301–304.
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Section 3.6.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Double counting for a transitive action: if `B ∩ φ • C` has at least `k` elements for every
`φ`, then `k * |V| ≤ |B| * |C|`. -/
theorem card_mul_card_le_of_forall_le_card_inter [Fintype V] [DecidableEq V]
    (hvt : G.IsVertexTransitive)
    (B C : Finset V) {k : ℕ} (h : ∀ φ : G ≃g G, k ≤ #(B ∩ C.image φ)) :
    k * Fintype.card V ≤ #B * #C := by
  classical
  let Γ := G ≃g G
  have : Fintype Γ := Fintype.ofFinite _
  -- the triples `(φ, x, y)` with `x ∈ B`, `y ∈ C` and `φ y = x`
  let T : Finset (Γ × V × V) := {t | t.2.1 ∈ B ∧ t.2.2 ∈ C ∧ t.1 • t.2.2 = t.2.1}
  -- count by `φ`
  have h1 : k * Fintype.card Γ ≤ #T := by
    rw [card_eq_sum_card_fiberwise (f := fun t : Γ × V × V ↦ t.1) (t := univ)
      fun _ _ ↦ mem_univ _]
    have hfib : ∀ φ ∈ (univ : Finset Γ), k ≤ #{t ∈ T | t.1 = φ} := by
      intro φ _
      refine (h φ).trans (card_le_card_of_injOn (fun x ↦ (φ, x, φ.symm x)) ?_ ?_)
      · intro x hx
        rw [mem_coe, mem_inter] at hx
        obtain ⟨hxB, hxC⟩ := hx
        obtain ⟨y, hy, hyx⟩ := mem_image.1 hxC
        simp only [mem_coe, mem_filter, T, mem_filter, mem_univ, true_and]
        have hyx' : φ.symm x = y := by rw [← hyx]; exact φ.symm_apply_apply y
        refine ⟨⟨hxB, hyx' ▸ hy, ?_⟩, trivial⟩
        rw [RelIso.smul_def]
        exact φ.apply_symm_apply x
      · intro x _ y _ hxy
        exact congrArg (fun t : Γ × V × V ↦ t.2.1) hxy
    calc k * Fintype.card Γ = ∑ _φ ∈ (univ : Finset Γ), k := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hfib
  -- count by `(x, y) ∈ B × C`
  have h2 : #T * Fintype.card V ≤ #B * #C * Fintype.card Γ := by
    -- the fibre sizes `#{φ | φ y = x}` do not depend on `x`, by vertex-transitivity
    have hconst (x x' y : V) : #{φ : Γ | φ • y = x} = #{φ : Γ | φ • y = x'} := by
      obtain ⟨ψ, hψ⟩ := isVertexTransitive_iff.1 hvt x x'
      refine card_nbij' (fun φ ↦ ψ * φ) (fun φ ↦ ψ⁻¹ * φ) ?_ ?_ ?_ ?_
      · intro φ hφ
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hφ ⊢
        rw [mul_smul, hφ, RelIso.smul_def, hψ]
      · intro φ hφ
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hφ ⊢
        rw [mul_smul, hφ, ← hψ, ← RelIso.smul_def, inv_smul_smul]
      · intro φ _
        exact inv_mul_cancel_left ψ φ
      · intro φ _
        exact mul_inv_cancel_left ψ φ
    have hsum (y : V) : ∑ x : V, #{φ : Γ | φ • y = x} = Fintype.card Γ := by
      rw [← card_eq_sum_card_fiberwise (f := fun φ : Γ ↦ φ • y) (t := univ)
        fun _ _ ↦ mem_univ _, card_univ]
    have hstab (x y : V) : #{φ : Γ | φ • y = x} * Fintype.card V = Fintype.card Γ := by
      rw [← hsum y, sum_congr rfl (fun x' _ ↦ hconst x' x y), sum_const, card_univ,
        smul_eq_mul, mul_comm]
    -- fibre decomposition over `(x, y)`
    have hT : #T = ∑ p ∈ B ×ˢ C, #{φ : Γ | φ • p.2 = p.1} := by
      rw [card_eq_sum_card_fiberwise (f := fun t : Γ × V × V ↦ t.2) (t := B ×ˢ C) ?_]
      · refine sum_congr rfl fun p hp ↦ ?_
        rw [mem_product] at hp
        refine card_nbij' (fun t ↦ t.1) (fun φ ↦ (φ, p)) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [mem_coe, mem_filter, T, mem_filter, mem_univ, true_and] at ht
          obtain ⟨⟨-, -, hs⟩, he⟩ := ht
          simp only [mem_coe, mem_filter, mem_univ, true_and]
          rw [← he]
          exact hs
        · intro φ hφ
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hφ
          simp only [mem_coe, mem_filter, T, mem_filter, mem_univ, true_and]
          exact ⟨⟨hp.1, hp.2, hφ⟩, trivial⟩
        · intro t ht
          simp only [mem_coe, mem_filter] at ht
          obtain ⟨-, he⟩ := ht
          exact Prod.ext rfl he.symm
        · intro φ _
          rfl
      · intro t ht
        simp only [mem_coe, T, mem_filter, mem_univ, true_and] at ht
        exact mem_coe.2 (mem_product.2 ⟨ht.1, ht.2.1⟩)
    rw [hT, sum_mul]
    rw [sum_congr rfl (fun p _ ↦ hstab p.1 p.2), sum_const, card_product, smul_eq_mul]
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨1⟩
  have := Nat.mul_le_mul_right (Fintype.card V) h1
  rw [mul_assoc] at this
  have h3 := this.trans h2
  have h4 : Fintype.card Γ * (k * Fintype.card V) ≤ Fintype.card Γ * (#B * #C) := by
    calc Fintype.card Γ * (k * Fintype.card V) = k * (Fintype.card Γ * Fintype.card V) :=
          mul_left_comm _ _ _
      _ ≤ #B * #C * Fintype.card Γ := h3
      _ = Fintype.card Γ * (#B * #C) := mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h4 hΓ


/-! ### Regularity and two-connectivity -/

/-- Automorphisms preserve degrees. -/
theorem Iso.degree_apply [Fintype V] [DecidableRel G.Adj] (φ : G ≃g G) (v : V) :
    G.degree (φ v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine (card_bij (fun w _ ↦ φ w) ?_ ?_ ?_).symm
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact φ.map_adj_iff.2 hw
  · intro a _ b _ h
    exact φ.injective h
  · intro w hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    rw [mem_neighborFinset] at hw ⊢
    have := φ.symm.map_adj_iff (v := φ v) (w := w)
    rw [φ.symm_apply_apply] at this
    exact this.2 hw

/-- A vertex-transitive graph is regular. -/
theorem IsVertexTransitive.exists_isRegularOfDegree [Fintype V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hV : Nonempty V) : ∃ k, G.IsRegularOfDegree k := by
  obtain ⟨v⟩ := hV
  refine ⟨G.degree v, fun w ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.1 hvt v w
  exact φ.degree_apply v


/-- A finite graph has a longest path. -/
theorem exists_isPath_forall_length_le [Finite V] [Nonempty V] :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  let L : Finset ℕ := (Finset.range (Nat.card V + 1)).filter
    fun n ↦ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hL : L.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [L, mem_filter, mem_range]
    exact ⟨Nat.succ_pos _, v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨n, hn, hmax⟩ := L.exists_max_image id hL
  simp only [L, mem_filter, mem_range] at hn
  obtain ⟨-, u, v, p, hp, rfl⟩ := hn
  refine ⟨u, v, p, hp, fun a b q hq ↦ ?_⟩
  have hqL : q.length ∈ L := by
    simp only [L, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le hq.length_lt_natCard.le, a, b, q, hq, rfl⟩
  exact hmax _ hqL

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
  · -- `p` is trivial, so the longest path has length `0` and `x = u`.
    obtain ⟨q, hq⟩ := (hG.preconnected x u).exists_isPath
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
      -- `u` occurs only at the start of `p`, before `r.penultimate`
      have hu_drop : u ∉ (p.dropUntil r.penultimate hmem).support := by
        intro hu
        set t := p.takeUntil r.penultimate hmem
        have htake_nil : ¬t.Nil := Walk.not_nil_of_ne hpen.symm
        have hnd := hp.support_nodup
        have hspec := congrArg Walk.support (Walk.take_spec p hmem)
        rw [← hspec, Walk.support_append_eq_support_dropLast_append] at hnd
        rw [List.nodup_append'] at hnd
        refine hnd.2.2 ?_ hu
        -- `u` is the head of `t.support`, and the last vertex of `t` is `r.penultimate ≠ u`
        have hsplit : t.support = u :: t.support.tail := by
          have h := List.cons_head_tail (l := t.support) (Walk.support_ne_nil t)
          rw [Walk.head_support] at h
          exact h.symm
        have htail : t.support.tail ≠ [] := by
          intro h
          apply htake_nil
          rw [Walk.nil_iff_support_eq]
          rw [hsplit, h]
        rw [hsplit, List.dropLast_cons_of_ne_nil htail, List.mem_cons]
        exact .inl rfl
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


/-- A connected vertex-transitive graph has no cut vertex. -/
theorem IsVertexTransitive.not_isCutVertex [Finite V] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) (w : V) : ¬G.IsCutVertex w := by
  have := hG.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := exists_isPath_forall_length_le (G := G)
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt u w
  rw [← hφ]
  exact fun hw ↦ not_isCutVertex_of_forall_length_le (p := p) hG hp hmax (φ.isCutVertex_iff.1 hw)


/-- A connected vertex-transitive graph on at least three vertices is `2`-vertex-connected. -/
theorem IsVertexTransitive.isVertexConnected_two [Fintype V] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) : G.IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff]
  refine ⟨?_, hG, hvt.not_isCutVertex hG⟩
  rw [ENat.card_eq_coe_fintype_card]
  exact_mod_cast hV


/-- A connected vertex-transitive graph on at least three vertices has minimum degree at least
two. -/
theorem IsVertexTransitive.two_le_degree [Fintype V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (v : V) :
    2 ≤ G.degree v := by
  classical
  by_contra hlt
  push Not at hlt
  -- some other vertex exists, so `v` has a neighbour
  obtain ⟨w₀, hw₀⟩ : ∃ w, w ≠ v := Fintype.exists_ne_of_one_lt_card (by omega) v
  have hpos : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).2 (by
    obtain ⟨q, -⟩ := (hG.preconnected v w₀).exists_isPath
    have hqnil : ¬q.Nil := Walk.not_nil_of_ne hw₀.symm
    exact ⟨_, q.adj_snd hqnil⟩)
  have hdeg : G.degree v = 1 := by omega
  obtain ⟨w, hw, huniq⟩ := (degree_eq_one_iff_existsUnique_adj).1 hdeg
  -- `w` separates `v` from any third vertex
  obtain ⟨z, hzv, hzw⟩ : ∃ z, z ≠ v ∧ z ≠ w := by
    by_contra h
    push Not at h
    have hsub : (univ : Finset V) ⊆ {v, w} := fun a _ ↦ by
      simp only [mem_insert, mem_singleton]
      by_cases hav : a = v
      · exact .inl hav
      · exact .inr (h a hav)
    have := card_le_card hsub
    have h2 : #({v, w} : Finset V) ≤ 2 := (card_insert_le _ _).trans (by simp)
    rw [card_univ] at this
    omega
  refine hvt.not_isCutVertex hG w ?_
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨v, z, hw.ne, hzw, hG.preconnected v z, fun q ↦ ?_⟩
  have hqnil : ¬q.Nil := Walk.not_nil_of_ne hzv.symm
  have : q.snd = w := huniq _ (q.adj_snd hqnil)
  rw [← this]
  cases q with
  | nil => exact (hqnil Walk.Nil.nil).elim
  | cons h q => simp


/-- A connected `2`-regular graph on a finite vertex type has a cycle through all its vertices. -/
theorem exists_isCycle_length_eq_card_of_isRegularOfDegree_two [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) (h2 : G.IsRegularOfDegree 2) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = Fintype.card V := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_cycleGraph hG h2
  have hn : n = Fintype.card V := by
    rw [← Fintype.card_fin n]
    exact (Fintype.card_congr e.toEquiv).symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := by
    have h3 : 3 ≤ Fintype.card V := by
      obtain ⟨v⟩ := hG.nonempty
      have := h2 v
      have := G.degree_lt_card_verts v
      omega
    exact ⟨n - 3, by omega⟩
  refine ⟨e.symm (0 : Fin (m + 3)), (cycleGraph.cycle m).map e.symm.toHom,
    Walk.IsCycle.map (f := e.symm.toHom) e.symm.injective cycleGraph.isCycle_cycle, ?_⟩
  rw [Walk.length_map, cycleGraph.length_cycle, hn]



/-! ### Three-connectivity for degree at least three -/

section ThreeConnected

open scoped Classical in
/-- The exterior vertex boundary of a set `S`: vertices outside `S` adjacent to a vertex of
`S`. -/
private noncomputable def vbdry [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun w ↦ w ∉ S ∧ ∃ x ∈ S, G.Adj x w

private lemma mem_vbdry [Fintype V] {S : Finset V} {w : V} :
    w ∈ vbdry G S ↔ w ∉ S ∧ ∃ x ∈ S, G.Adj x w := by
  classical
  simp [vbdry]

private lemma exists_mem_vbdry_of_walk [Fintype V] {S : Finset V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ w ∈ p.support, w ∈ vbdry G S := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨w, hw, hwb⟩ := ih hy hb
      exact ⟨w, by simp [hw], hwb⟩
    · exact ⟨y, by simp, mem_vbdry.2 ⟨hy, x, ha, hxy⟩⟩

private lemma two_le_card_vbdry [Fintype V] [DecidableEq V] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty)
    (hS' : (univ \ (S ∪ vbdry G S)).Nonempty) : 2 ≤ #(vbdry G S) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hS'
  have hbS : b ∉ S := fun h ↦ (mem_sdiff.1 hb).2 (mem_union_left _ h)
  have hbB : b ∉ vbdry G S := fun h ↦ (mem_sdiff.1 hb).2 (mem_union_right _ h)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hlt) with h0 | h1
  · obtain ⟨p⟩ := hG a b
    obtain ⟨w, -, hw⟩ := exists_mem_vbdry_of_walk p ha hbS
    rw [Finset.card_eq_zero.1 h0] at hw
    exact notMem_empty w hw
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
    have hac : a ≠ c := fun h ↦ by
      have hcB : c ∈ vbdry G S := by rw [hc]; exact mem_singleton_self c
      exact (mem_vbdry.1 (h ▸ hcB)).1 ha
    have hbc : b ≠ c := fun h ↦ by
      have hcB : c ∈ vbdry G S := by rw [hc]; exact mem_singleton_self c
      exact hbB (h ▸ hcB)
    refine hvt.not_isCutVertex hG c ?_
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨a, b, hac, hbc, hG.preconnected a b, fun p ↦ ?_⟩
    obtain ⟨w, hw, hwb⟩ := exists_mem_vbdry_of_walk p ha hbS
    rw [hc, mem_singleton] at hwb
    exact hwb ▸ hw

private def IsFragment [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ #(vbdry G S) ≤ 2 ∧ (univ \ (S ∪ vbdry G S)).Nonempty

private lemma vbdry_compl_subset [Fintype V] [DecidableEq V] {S : Finset V} :
    vbdry G (univ \ (S ∪ vbdry G S)) ⊆ vbdry G S := by
  intro w hw
  obtain ⟨hw', z, hz, hzw⟩ := mem_vbdry.1 hw
  have hzS : z ∉ S := fun h ↦ (mem_sdiff.1 hz).2 (mem_union_left _ h)
  have hzB : z ∉ vbdry G S := fun h ↦ (mem_sdiff.1 hz).2 (mem_union_right _ h)
  have hwU : w ∈ S ∪ vbdry G S := by
    by_contra h
    exact hw' (mem_sdiff.2 ⟨mem_univ w, h⟩)
  rcases mem_union.1 hwU with hwS | hwB
  · exact (hzB (mem_vbdry.2 ⟨hzS, w, hwS, hzw.symm⟩)).elim
  · exact hwB

private lemma isFragment_compl [Fintype V] [DecidableEq V] {S : Finset V} (hS : IsFragment G S) :
    IsFragment G (univ \ (S ∪ vbdry G S)) := by
  refine ⟨hS.2.2, (card_le_card vbdry_compl_subset).trans hS.2.1, ?_⟩
  obtain ⟨a, ha⟩ := hS.1
  refine ⟨a, mem_sdiff.2 ⟨mem_univ a, fun h ↦ ?_⟩⟩
  rcases mem_union.1 h with h1 | h2
  · exact (mem_sdiff.1 h1).2 (mem_union_left _ ha)
  · exact (mem_vbdry.1 (vbdry_compl_subset h2)).1 ha

private lemma vbdry_image_iso [Fintype V] [DecidableEq V] (φ : G ≃g G) (S : Finset V) :
    vbdry G (S.image φ) = (vbdry G S).image φ := by
  ext w
  simp only [mem_vbdry, mem_image]
  constructor
  · rintro ⟨hw, x, ⟨a, ha, rfl⟩, hax⟩
    refine ⟨φ.symm w, ⟨fun h ↦ hw ⟨φ.symm w, h, φ.apply_symm_apply w⟩, a, ha, ?_⟩,
      φ.apply_symm_apply w⟩
    exact φ.map_adj_iff.1 (by simpa using hax)
  · rintro ⟨y, ⟨hy, a, ha, hay⟩, rfl⟩
    refine ⟨fun ⟨b, hb, hby⟩ ↦ hy (φ.injective hby ▸ hb), φ a, ⟨a, ha, rfl⟩, φ.map_adj_iff.2 hay⟩

private lemma isFragment_image_iso [Fintype V] [DecidableEq V] (φ : G ≃g G) {S : Finset V}
    (hS : IsFragment G S) :
    IsFragment G (S.image φ) := by
  refine ⟨hS.1.image φ, ?_, ?_⟩
  · rw [vbdry_image_iso, card_image_of_injective _ φ.injective]
    exact hS.2.1
  · obtain ⟨b, hb⟩ := hS.2.2
    refine ⟨φ b, mem_sdiff.2 ⟨mem_univ _, fun h ↦ ?_⟩⟩
    rw [vbdry_image_iso, ← image_union, mem_image] at h
    obtain ⟨c, hc, hcb⟩ := h
    exact (mem_sdiff.1 hb).2 (φ.injective hcb ▸ hc)

private lemma vbdry_inter_subset_grid [Fintype V] [DecidableEq V] {X T_X X' Y T_Y Y' : Finset V}
    (hX : ∀ w, w ∈ X ∨ w ∈ T_X ∨ w ∈ X') (hY : ∀ w, w ∈ Y ∨ w ∈ T_Y ∨ w ∈ Y')
    (hXX' : ∀ a ∈ X, ∀ b ∈ X', ¬G.Adj a b) (hYY' : ∀ a ∈ Y, ∀ b ∈ Y', ¬G.Adj a b) :
    vbdry G (X ∩ Y) ⊆ (T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y) := by
  intro w hw
  obtain ⟨hwXY, a, ha, haw⟩ := mem_vbdry.1 hw
  obtain ⟨haX, haY⟩ := mem_inter.1 ha
  rcases hX w with hwX | hwTX | hwX'
  · rcases hY w with hwY | hwTY | hwY'
    · exact (hwXY (mem_inter.2 ⟨hwX, hwY⟩)).elim
    · exact mem_union_right _ (mem_inter.2 ⟨hwX, hwTY⟩)
    · exact (hYY' a haY w hwY' haw).elim
  · rcases hY w with hwY | hwTY | hwY'
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hwTX, hwY⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hwTX, hwTY⟩))
    · exact (hYY' a haY w hwY' haw).elim
  · exact (hXX' a haX w hwX' haw).elim

private lemma card_grid_sum [DecidableEq V] {X T_X X' Y T_Y Y' : Finset V}
    (hXcov : ∀ w, w ∈ X ∨ w ∈ T_X ∨ w ∈ X')
    (hX1 : Disjoint X T_X) (hX2 : Disjoint X X') (hX3 : Disjoint T_X X')
    (hYcov : ∀ w, w ∈ Y ∨ w ∈ T_Y ∨ w ∈ Y')
    (hY1 : Disjoint Y T_Y) (hY2 : Disjoint Y Y') (hY3 : Disjoint T_Y Y') :
    #((T_X ∩ Y) ∪ (T_X ∩ T_Y) ∪ (X ∩ T_Y)) + #((T_X ∩ Y') ∪ (T_X ∩ T_Y) ∪ (X' ∩ T_Y)) =
      #T_X + #T_Y := by
  have hd1 : Disjoint (T_X ∩ Y) (T_X ∩ T_Y) := hY1.mono inter_subset_right inter_subset_right
  have hd2 : Disjoint ((T_X ∩ Y) ∪ (T_X ∩ T_Y)) (X ∩ T_Y) := by
    refine disjoint_union_left.2 ⟨?_, ?_⟩
    · exact hX1.symm.mono inter_subset_left inter_subset_left
    · exact hX1.symm.mono inter_subset_left inter_subset_left
  have hd3 : Disjoint (T_X ∩ Y') (T_X ∩ T_Y) := hY3.symm.mono inter_subset_right inter_subset_right
  have hd4 : Disjoint ((T_X ∩ Y') ∪ (T_X ∩ T_Y)) (X' ∩ T_Y) := by
    refine disjoint_union_left.2 ⟨?_, ?_⟩
    · exact hX3.mono inter_subset_left inter_subset_left
    · exact hX3.mono inter_subset_left inter_subset_left
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
    card_union_of_disjoint hd4, card_union_of_disjoint hd3]
  have hTX : #(T_X ∩ Y) + #(T_X ∩ T_Y) + #(T_X ∩ Y') = #T_X := by
    have hdisj : Disjoint ((T_X ∩ Y) ∪ (T_X ∩ T_Y)) (T_X ∩ Y') := by
      refine disjoint_union_left.2 ⟨?_, ?_⟩
      · exact hY2.mono inter_subset_right inter_subset_right
      · exact hY3.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [mem_union, mem_inter]
    rcases hYcov w with hw | hw | hw <;> tauto
  have hTY : #(X ∩ T_Y) + #(T_X ∩ T_Y) + #(X' ∩ T_Y) = #T_Y := by
    have hd5 : Disjoint (X ∩ T_Y) (T_X ∩ T_Y) := hX1.mono inter_subset_left inter_subset_left
    have hdisj : Disjoint ((X ∩ T_Y) ∪ (T_X ∩ T_Y)) (X' ∩ T_Y) := by
      refine disjoint_union_left.2 ⟨?_, ?_⟩
      · exact hX2.mono inter_subset_left inter_subset_left
      · exact hX3.mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hd5, ← card_union_of_disjoint hdisj]
    congr 1
    ext w
    simp only [mem_union, mem_inter]
    rcases hXcov w with hw | hw | hw <;> tauto
  omega

private lemma partition_of_vbdry [Fintype V] [DecidableEq V] (S : Finset V) :
    (∀ w, w ∈ S ∨ w ∈ vbdry G S ∨ w ∈ univ \ (S ∪ vbdry G S)) ∧
      Disjoint S (vbdry G S) ∧ Disjoint S (univ \ (S ∪ vbdry G S)) ∧
      Disjoint (vbdry G S) (univ \ (S ∪ vbdry G S)) ∧
      (∀ a ∈ S, ∀ b ∈ univ \ (S ∪ vbdry G S), ¬G.Adj a b) := by
  refine ⟨fun w ↦ ?_, Finset.disjoint_left.2 fun w hw hwb ↦ (mem_vbdry.1 hwb).1 hw,
    Finset.disjoint_left.2 fun w hw hwc ↦ (mem_sdiff.1 hwc).2 (mem_union_left _ hw),
    Finset.disjoint_left.2 fun w hw hwc ↦ (mem_sdiff.1 hwc).2 (mem_union_right _ hw),
    fun a ha b hb hab ↦ ?_⟩
  · by_cases h1 : w ∈ S
    · exact .inl h1
    · by_cases h2 : w ∈ vbdry G S
      · exact .inr (.inl h2)
      · exact .inr (.inr (mem_sdiff.2 ⟨mem_univ w, fun h ↦ (mem_union.1 h).elim h1 h2⟩))
  · have hbS : b ∉ S := fun h ↦ (mem_sdiff.1 hb).2 (mem_union_left _ h)
    exact (mem_sdiff.1 hb).2 (mem_union_right _ (mem_vbdry.2 ⟨hbS, a, ha, hab⟩))

private lemma exists_isFragment_of_forall_walk_mem [Fintype V] [DecidableEq V] {u v x y : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hcut : ∀ p : G.Walk x y, ∃ w ∈ p.support, w ≠ u → w = v) :
    ∃ S : Finset V, IsFragment G S := by
  classical
  let S₀ : Finset V := univ.filter fun z ↦
    z ≠ u ∧ z ≠ v ∧ ∃ p : G.Walk x z, ∀ w ∈ p.support, w ≠ u ∧ w ≠ v
  have hxS₀ : x ∈ S₀ := mem_filter.2 ⟨mem_univ x, hxu, hxv, Walk.nil, by simp [hxu, hxv]⟩
  have hsub : vbdry G S₀ ⊆ {u, v} := by
    intro w hw
    obtain ⟨hwS, z, hz, hzw⟩ := mem_vbdry.1 hw
    obtain ⟨-, -, -, p, hp⟩ := mem_filter.1 hz
    by_contra hwuv
    simp only [mem_insert, mem_singleton, not_or] at hwuv
    refine hwS (mem_filter.2 ⟨mem_univ w, hwuv.1, hwuv.2, p.concat hzw, fun t ht ↦ ?_⟩)
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hp t ht
    · exact hwuv
  have hyS₀ : y ∉ S₀ := by
    intro hy
    obtain ⟨-, -, -, p, hp⟩ := mem_filter.1 hy
    obtain ⟨w, hw, hwuv⟩ := hcut p
    exact (hp w hw).2 (hwuv (hp w hw).1)
  have hyB₀ : y ∉ vbdry G S₀ := fun h ↦ by
    have := hsub h
    simp only [mem_insert, mem_singleton] at this
    exact this.elim hyu hyv
  exact ⟨S₀, ⟨x, hxS₀⟩, (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp)),
    ⟨y, mem_sdiff.2 ⟨mem_univ y, fun h ↦ (mem_union.1 h).elim hyS₀ hyB₀⟩⟩⟩

private lemma disjoint_of_isAtom [Fintype V] [DecidableEq V] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) {A B : Finset V} (hA : IsFragment G A)
    (hmin : ∀ S, IsFragment G S → #A ≤ #S) (hB : IsFragment G B) (hBcard : #B = #A)
    (hBA : B ≠ A) : Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hABne : (A ∩ B).Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  set T_A := vbdry G A
  set T_B := vbdry G B
  set A' := univ \ (A ∪ T_A)
  set B' := univ \ (B ∪ T_B)
  obtain ⟨hAcov, hA_d1, hA_d2, hA_d3, hAA'⟩ := partition_of_vbdry (G := G) A
  obtain ⟨hBcov, hB_d1, hB_d2, hB_d3, hBB'⟩ := partition_of_vbdry (G := G) B
  have hAB_lt : #(A ∩ B) < #A := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h ↦ ?_⟩)
    have hsub : A ⊆ B := h ▸ inter_subset_right
    exact hBA (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hAB_compl : (univ \ ((A ∩ B) ∪ vbdry G (A ∩ B))).Nonempty := by
    obtain ⟨z, hz⟩ := hA.2.2
    refine ⟨z, mem_sdiff.2 ⟨mem_univ z, fun h ↦ ?_⟩⟩
    rcases mem_union.1 h with h1 | h2
    · exact (mem_sdiff.1 hz).2 (mem_union_left _ (mem_inter.1 h1).1)
    · obtain ⟨-, a, ha, haz⟩ := mem_vbdry.1 h2
      exact hAA' a (mem_inter.1 ha).1 z hz haz
  have hAB_bdry : 3 ≤ #(vbdry G (A ∩ B)) := by
    by_contra hlt
    have hfrag : IsFragment G (A ∩ B) := ⟨hABne, by omega, hAB_compl⟩
    have := hmin _ hfrag
    omega
  have hgrid := card_grid_sum hAcov hA_d1 hA_d2 hA_d3 hBcov hB_d1 hB_d2 hB_d3
  have hsub1 : vbdry G (A ∩ B) ⊆ (T_A ∩ B) ∪ (T_A ∩ T_B) ∪ (A ∩ T_B) :=
    vbdry_inter_subset_grid hAcov hBcov hAA' hBB'
  have hsub2 : vbdry G (A' ∩ B') ⊆ (T_A ∩ B') ∪ (T_A ∩ T_B) ∪ (A' ∩ T_B) :=
    vbdry_inter_subset_grid (fun w ↦ by rcases hAcov w with h | h | h <;> tauto)
      (fun w ↦ by rcases hBcov w with h | h | h <;> tauto)
      (fun a ha b hb h ↦ hAA' b hb a ha h.symm)
      (fun a ha b hb h ↦ hBB' b hb a ha h.symm)
  have hc1 : 3 ≤ #((T_A ∩ B) ∪ (T_A ∩ T_B) ∪ (A ∩ T_B)) := hAB_bdry.trans (card_le_card hsub1)
  have hc2 : #((T_A ∩ B') ∪ (T_A ∩ T_B) ∪ (A' ∩ T_B)) ≤ 1 := by
    change #((T_A ∩ B) ∪ (T_A ∩ T_B) ∪ (A ∩ T_B)) +
      #((T_A ∩ B') ∪ (T_A ∩ T_B) ∪ (A' ∩ T_B)) = #T_A + #T_B at hgrid
    have hTA2 : #T_A ≤ 2 := hA.2.1; have hTB2 : #T_B ≤ 2 := hB.2.1; omega
  have hA'B'_empty : A' ∩ B' = ∅ := by
    by_contra hne'
    have hne'' : (A' ∩ B').Nonempty := Finset.ne_empty_iff_nonempty.1 hne'
    have hcompl : (univ \ ((A' ∩ B') ∪ vbdry G (A' ∩ B'))).Nonempty := by
      obtain ⟨z, hz⟩ := hABne
      refine ⟨z, mem_sdiff.2 ⟨mem_univ z, fun h ↦ ?_⟩⟩
      rcases mem_union.1 h with h1 | h2
      · exact Finset.disjoint_left.1 hA_d2 (mem_inter.1 hz).1 (mem_inter.1 h1).1
      · obtain ⟨-, a, ha, haz⟩ := mem_vbdry.1 h2
        exact hAA' z (mem_inter.1 hz).1 a (mem_inter.1 ha).1 haz.symm
    have h2 := two_le_card_vbdry hvt hG hne'' hcompl
    have hle := (card_le_card hsub2).trans hc2
    omega
  have hA'min : #A ≤ #A' := hmin A' (isFragment_compl hA)
  have hB'min : #A ≤ #B' := hmin B' (isFragment_compl hB)
  have hA'sub : A' ⊆ (B \ (A ∩ B)) ∪ (A' ∩ T_B) := by
    intro w hw
    rcases hBcov w with hwB | hwTB | hwB'
    · exact mem_union_left _
        (mem_sdiff.2 ⟨hwB, fun h ↦ Finset.disjoint_left.1 hA_d2 (mem_inter.1 h).1 hw⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hw, hwTB⟩)
    · exact (notMem_empty w (hA'B'_empty ▸ mem_inter.2 ⟨hw, hwB'⟩)).elim
  have hB'sub : B' ⊆ (A \ (A ∩ B)) ∪ (T_A ∩ B') := by
    intro w hw
    rcases hAcov w with hwA | hwTA | hwA'
    · exact mem_union_left _
        (mem_sdiff.2 ⟨hwA, fun h ↦ Finset.disjoint_left.1 hB_d2 (mem_inter.1 h).2 hw⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hwTA, hw⟩)
    · exact (notMem_empty w (hA'B'_empty ▸ mem_inter.2 ⟨hwA', hw⟩)).elim
  have hcardA' : #A' ≤ #B - #(A ∩ B) + #(A' ∩ T_B) := by
    refine (card_le_card hA'sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset inter_subset_right]
  have hcardB' : #B' ≤ #A - #(A ∩ B) + #(T_A ∩ B') := by
    refine (card_le_card hB'sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset inter_subset_left]
  have hsum_le : #(T_A ∩ B') + #(A' ∩ T_B) ≤ 1 := by
    have hdisj : Disjoint (T_A ∩ B') (A' ∩ T_B) :=
      hA_d3.mono inter_subset_left inter_subset_left
    rw [← card_union_of_disjoint hdisj]
    refine (card_le_card ?_).trans hc2
    intro w hw
    rcases mem_union.1 hw with h1 | h2
    · exact mem_union_left _ (mem_union_left _ h1)
    · exact mem_union_right _ h2
  have hAB_pos : 1 ≤ #(A ∩ B) := hABne.card_pos
  omega

private lemma compl_inter_atom_eq_empty [Fintype V] [DecidableEq V] (hvt : G.IsVertexTransitive)
    (hG : G.Connected) {A B : Finset V} (hA : IsFragment G A)
    (hmin : ∀ S, IsFragment G S → #A ≤ #S) (hA2 : 2 ≤ #A) (hB : IsFragment G B)
    (hBcard : #B = #A) (hAB_disj : Disjoint A B) {u₀ : V} (hu₀ : u₀ ∈ vbdry G A)
    (hu₀B : u₀ ∈ B) : (univ \ (A ∪ vbdry G A)) ∩ B = ∅ := by
  set T_A := vbdry G A
  set A' := univ \ (A ∪ T_A)
  set T_B := vbdry G B
  set B' := univ \ (B ∪ T_B)
  obtain ⟨hAcov, hA_d1, hA_d2, hA_d3, hAA'⟩ := partition_of_vbdry (G := G) A
  obtain ⟨hBcov, hB_d1, hB_d2, hB_d3, hBB'⟩ := partition_of_vbdry (G := G) B
  by_contra hne
  have hA'Bne : (A' ∩ B).Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  have hA'B_lt : #(A' ∩ B) < #A := by
    rw [← hBcard]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun h ↦ ?_⟩)
    have : u₀ ∈ A' ∩ B := h.symm ▸ hu₀B
    exact (mem_sdiff.1 (mem_inter.1 this).1).2 (mem_union_right _ hu₀)
  have hA'B_compl : (univ \ ((A' ∩ B) ∪ vbdry G (A' ∩ B))).Nonempty := by
    obtain ⟨z, hz⟩ := hB.2.2
    refine ⟨z, mem_sdiff.2 ⟨mem_univ z, fun h ↦ ?_⟩⟩
    rcases mem_union.1 h with h1 | h2
    · exact (mem_sdiff.1 hz).2 (mem_union_left _ (mem_inter.1 h1).2)
    · obtain ⟨-, a, ha, haz⟩ := mem_vbdry.1 h2
      exact hBB' a (mem_inter.1 ha).2 z hz haz
  have hA'B_bdry : 3 ≤ #(vbdry G (A' ∩ B)) := by
    by_contra hlt
    have := hmin _ ⟨hA'Bne, by omega, hA'B_compl⟩
    omega
  have hgrid := card_grid_sum (fun w ↦ by rcases hAcov w with h | h | h <;> tauto)
    hA_d3.symm hA_d2.symm hA_d1.symm hBcov hB_d1 hB_d2 hB_d3
  have hsub1 : vbdry G (A' ∩ B) ⊆ (T_A ∩ B) ∪ (T_A ∩ T_B) ∪ (A' ∩ T_B) :=
    vbdry_inter_subset_grid (fun w ↦ by rcases hAcov w with h | h | h <;> tauto) hBcov
      (fun a ha b hb h ↦ hAA' b hb a ha h.symm) hBB'
  have hsub2 : vbdry G (A ∩ B') ⊆ (T_A ∩ B') ∪ (T_A ∩ T_B) ∪ (A ∩ T_B) :=
    vbdry_inter_subset_grid hAcov (fun w ↦ by rcases hBcov w with h | h | h <;> tauto)
      hAA' (fun a ha b hb h ↦ hBB' b hb a ha h.symm)
  have hc1 : 3 ≤ #((T_A ∩ B) ∪ (T_A ∩ T_B) ∪ (A' ∩ T_B)) := hA'B_bdry.trans (card_le_card hsub1)
  have hc2 : #((T_A ∩ B') ∪ (T_A ∩ T_B) ∪ (A ∩ T_B)) ≤ 1 := by
    change #((T_A ∩ B) ∪ (T_A ∩ T_B) ∪ (A' ∩ T_B)) +
      #((T_A ∩ B') ∪ (T_A ∩ T_B) ∪ (A ∩ T_B)) = #T_A + #T_B at hgrid
    have hTA2 : #T_A ≤ 2 := hA.2.1; have hTB2 : #T_B ≤ 2 := hB.2.1; omega
  have hAB'_empty : A ∩ B' = ∅ := by
    by_contra hne'
    have hne'' : (A ∩ B').Nonempty := Finset.ne_empty_iff_nonempty.1 hne'
    have hcompl : (univ \ ((A ∩ B') ∪ vbdry G (A ∩ B'))).Nonempty := by
      obtain ⟨z, hz⟩ := hA'Bne
      refine ⟨z, mem_sdiff.2 ⟨mem_univ z, fun h ↦ ?_⟩⟩
      rcases mem_union.1 h with h1 | h2
      · exact Finset.disjoint_left.1 hA_d2 (mem_inter.1 h1).1 (mem_inter.1 hz).1
      · obtain ⟨-, a, ha, haz⟩ := mem_vbdry.1 h2
        exact hAA' a (mem_inter.1 ha).1 z (mem_inter.1 hz).1 haz
    have h2 := two_le_card_vbdry hvt hG hne'' hcompl
    have hle := (card_le_card hsub2).trans hc2
    omega
  have hA_sub_TB : A ⊆ A ∩ T_B := fun w hw ↦ by
    rcases hBcov w with hwB | hwTB | hwB'
    · exact (Finset.disjoint_left.1 hAB_disj hw hwB).elim
    · exact mem_inter.2 ⟨hw, hwTB⟩
    · exact (notMem_empty w (hAB'_empty ▸ mem_inter.2 ⟨hw, hwB'⟩)).elim
  have hle : #A ≤ 1 :=
    (card_le_card hA_sub_TB).trans ((card_le_card subset_union_right).trans hc2)
  omega

private lemma false_of_atom_eq_vbdry [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hdeg : ∀ v, 3 ≤ G.degree v)
    {A : Finset V} (hA : IsFragment G A) (hAeq2 : #A = 2) (φ : G ≃g G)
    (hAB_disj : Disjoint A (A.image φ)) (hB_eq_TA : A.image φ = vbdry G A) : False := by
  set B : Finset V := A.image φ
  have hBcard2 : #B = 2 := by rw [card_image_of_injective A φ.injective, hAeq2]
  obtain ⟨a₁, a₂, ha12, hAeq⟩ := Finset.card_eq_two.1 hAeq2
  obtain ⟨b₁, b₂, hb12, hBeq⟩ := Finset.card_eq_two.1 hBcard2
  have hcardAB : #(A ∪ B) = 4 := by
    rw [card_union_of_disjoint hAB_disj, hAeq2, hBcard2]
  have hnbr_A : ∀ w ∈ A, G.neighborFinset w = (A ∪ B).erase w ∧ G.degree w = 3 := by
    intro w hw
    have hsub : G.neighborFinset w ⊆ (A ∪ B).erase w := by
      intro z hz
      rw [mem_neighborFinset] at hz
      refine mem_erase.2 ⟨hz.ne', ?_⟩
      by_cases hzA : z ∈ A
      · exact mem_union_left _ hzA
      · exact mem_union_right _ (hB_eq_TA.symm ▸ mem_vbdry.2 ⟨hzA, w, hw, hz⟩)
    have hcard_er : #((A ∪ B).erase w) = 3 := by
      rw [card_erase_of_mem (mem_union_left _ hw), hcardAB]
    have hdw : 3 ≤ #(G.neighborFinset w) := by
      rw [card_neighborFinset_eq_degree]; exact hdeg w
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨heq, by rw [← card_neighborFinset_eq_degree, heq, hcard_er]⟩
  have ha₁A : a₁ ∈ A := by rw [hAeq]; simp
  have ha₂A : a₂ ∈ A := by rw [hAeq]; simp
  have ha12_adj : G.Adj a₁ a₂ := by
    have h := (hnbr_A a₁ ha₁A).1
    rw [← mem_neighborFinset, h]
    exact mem_erase.2 ⟨ha12.symm, mem_union_left _ ha₂A⟩
  have hb12_adj : G.Adj b₁ b₂ := by
    have hφa₁ : φ a₁ ∈ B := mem_image.2 ⟨a₁, ha₁A, rfl⟩
    have hφa₂ : φ a₂ ∈ B := mem_image.2 ⟨a₂, ha₂A, rfl⟩
    have hφne : φ a₁ ≠ φ a₂ := fun h ↦ ha12 (φ.injective h)
    have hφadj : G.Adj (φ a₁) (φ a₂) := φ.map_adj_iff.2 ha12_adj
    rw [hBeq] at hφa₁ hφa₂
    simp only [mem_insert, mem_singleton] at hφa₁ hφa₂
    rcases hφa₁ with h1 | h1 <;> rcases hφa₂ with h2 | h2
    · exact (hφne (h1.trans h2.symm)).elim
    · rwa [h1, h2] at hφadj
    · exact (h1 ▸ h2 ▸ hφadj).symm
    · exact (hφne (h1.trans h2.symm)).elim
  obtain ⟨d, hreg⟩ := hvt.exists_isRegularOfDegree ⟨a₁⟩
  have hd3 : d = 3 := (hreg a₁).symm.trans (hnbr_A a₁ ha₁A).2
  have hnbr_B : ∀ w ∈ B, G.neighborFinset w ⊆ A ∪ B := by
    intro w hw
    have hsub : (A ∪ B).erase w ⊆ G.neighborFinset w := by
      intro z hz
      obtain ⟨hzw, hzAB⟩ := mem_erase.1 hz
      rw [mem_neighborFinset]
      rcases mem_union.1 hzAB with hzA | hzB
      · have := (hnbr_A z hzA).1
        have hw_mem : w ∈ G.neighborFinset z := by
          rw [this]
          exact mem_erase.2 ⟨hzw.symm, mem_union_right _ hw⟩
        rw [mem_neighborFinset] at hw_mem
        exact hw_mem.symm
      · rw [hBeq] at hw hzB
        simp only [mem_insert, mem_singleton] at hw hzB
        rcases hw with rfl | rfl <;> rcases hzB with rfl | rfl
        · exact (hzw rfl).elim
        · exact hb12_adj
        · exact hb12_adj.symm
        · exact (hzw rfl).elim
    have hcard_er : #((A ∪ B).erase w) = 3 := by
      rw [card_erase_of_mem (mem_union_right _ hw), hcardAB]
    have hdw : #(G.neighborFinset w) = 3 := by
      rw [card_neighborFinset_eq_degree, hreg w, hd3]
    rw [← Finset.eq_of_subset_of_card_le hsub (by omega)]
    exact erase_subset w (A ∪ B)
  obtain ⟨z, hz⟩ := hA.2.2
  have hzAB : z ∉ A ∪ B := by
    rw [hB_eq_TA]; exact (mem_sdiff.1 hz).2
  obtain ⟨p⟩ := hG a₁ z
  obtain ⟨w, -, hw⟩ := exists_mem_vbdry_of_walk p (mem_union_left _ ha₁A) hzAB
  obtain ⟨hwAB, t, htAB, htw⟩ := mem_vbdry.1 hw
  rcases mem_union.1 htAB with htA | htB
  · have := (hnbr_A t htA).1
    have hw_er : w ∈ (A ∪ B).erase t := this ▸ (mem_neighborFinset G t w).2 htw
    exact hwAB (mem_of_mem_erase hw_er)
  · exact hwAB (hnbr_B t htB ((mem_neighborFinset G t w).2 htw))

/-- In a connected finite vertex-transitive graph of degree at least three, no pair of vertices
separates the graph. -/
theorem IsVertexTransitive.exists_walk_avoiding_pair [Fintype V] [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hG : G.Connected) (hdeg : ∀ v, 3 ≤ G.degree v) {u v x y : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    ∃ q : G.Walk x y, ∀ w ∈ q.support, w ≠ u ∧ w ≠ v := by
  classical
  by_contra hcut
  push Not at hcut
  obtain ⟨S₀, hS₀⟩ := exists_isFragment_of_forall_walk_mem hxu hxv hyu hyv hcut
  let Frags : Finset (Finset V) := univ.filter fun S ↦ IsFragment G S
  have hFrags : Frags.Nonempty := ⟨S₀, mem_filter.2 ⟨mem_univ _, hS₀⟩⟩
  obtain ⟨A, hA_mem, hAmin⟩ := Frags.exists_min_image Finset.card hFrags
  have hA : IsFragment G A := (mem_filter.1 hA_mem).2
  have hmin : ∀ S, IsFragment G S → #A ≤ #S := fun S hS ↦
    hAmin S (mem_filter.2 ⟨mem_univ _, hS⟩)
  have hA2 : 2 ≤ #A := by
    by_contra hlt
    have hA1 : #A = 1 := by
      have := hA.1.card_pos
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA1
    have hsub : G.neighborFinset a ⊆ vbdry G {a} := fun w hw ↦ by
      rw [mem_neighborFinset] at hw
      exact mem_vbdry.2 ⟨by simp [hw.ne'], a, mem_singleton_self a, hw⟩
    have h1 := hdeg a
    rw [← card_neighborFinset_eq_degree] at h1
    have h2 := (card_le_card hsub).trans hA.2.1
    omega
  set T_A := vbdry G A
  have hTA_pos : 2 ≤ #T_A := two_le_card_vbdry hvt hG hA.1 hA.2.2
  obtain ⟨u₀, hu₀⟩ : T_A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a₀, ha₀⟩ := hA.1
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt a₀ u₀
  let B : Finset V := A.image φ
  have hB : IsFragment G B := isFragment_image_iso φ hA
  have hBcard : #B = #A := card_image_of_injective A φ.injective
  have hu₀B : u₀ ∈ B := mem_image.2 ⟨a₀, ha₀, hφ⟩
  have hBA : B ≠ A := fun h ↦ (mem_vbdry.1 hu₀).1 (h ▸ hu₀B)
  have hAB_disj : Disjoint A B := disjoint_of_isAtom hvt hG hA hmin hB hBcard hBA
  have hA'B_empty := compl_inter_atom_eq_empty hvt hG hA hmin hA2 hB hBcard hAB_disj hu₀ hu₀B
  obtain ⟨hAcov, -, -, -, -⟩ := partition_of_vbdry (G := G) A
  have hB_sub_TA : B ⊆ T_A := fun w hw ↦ by
    rcases hAcov w with hwA | hwTA | hwA'
    · exact (Finset.disjoint_left.1 hAB_disj hwA hw).elim
    · exact hwTA
    · exact (notMem_empty w (hA'B_empty ▸ mem_inter.2 ⟨hwA', hw⟩)).elim
  have hAeq2 : #A = 2 := by
    have := (card_le_card hB_sub_TA).trans hA.2.1
    omega
  have hTA2 : #T_A ≤ 2 := hA.2.1
  have hB_eq_TA : B = T_A := Finset.eq_of_subset_of_card_le hB_sub_TA (by omega)
  exact false_of_atom_eq_vbdry hvt hG hdeg hA hAeq2 φ hAB_disj hB_eq_TA
end ThreeConnected

/-! ### Babai's theorem -/

/-- **Babai's theorem (Godsil–Royle, Theorem 3.6.3).** A connected finite vertex-transitive graph
on `n ≥ 3` vertices has a cycle of length `ℓ` with `3n ≤ ℓ²`. -/
theorem exists_isCycle_three_mul_card_le_length_sq [Fintype V] (hG : G.Connected)
    (hvt : G.IsVertexTransitive) (hV : 3 ≤ Fintype.card V) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 3 * Fintype.card V ≤ c.length ^ 2 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨d, hd⟩ := hvt.exists_isRegularOfDegree hne
  obtain ⟨v₀⟩ := hne
  have h2d : 2 ≤ d := hd v₀ ▸ hvt.two_le_degree hG hV v₀
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨u, c, hc, hlen⟩ := exists_isCycle_length_eq_card_of_isRegularOfDegree_two hG hd
    refine ⟨u, c, hc, ?_⟩
    rw [hlen, sq]
    exact Nat.mul_le_mul_right _ hV
  have h3d : 3 ≤ d := by omega
  have h2conn : G.IsVertexConnected 2 := hvt.isVertexConnected_two hG hV
  have hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    obtain ⟨v₁, hv₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v₀
    obtain ⟨c, hc, -⟩ := h2conn.exists_isCycle_mem_support hv₁.symm
    exact ⟨v₀, c, hc⟩
  obtain ⟨u, c, hc, hmax⟩ := exists_isCycle_forall_length_le hex
  refine ⟨u, c, hc, ?_⟩
  have hcard : #c.support.toFinset = c.length := IsCycle.card_support_toFinset hc
  have hbound : 3 * Fintype.card V ≤ #c.support.toFinset * #c.support.toFinset := by
    refine card_mul_card_le_of_forall_le_card_inter hvt c.support.toFinset c.support.toFinset
      fun φ ↦ ?_
    let d : G.Walk (φ u) (φ u) := c.map φ.toHom
    have hd_cyc : d.IsCycle := Walk.IsCycle.map (f := φ.toHom) φ.injective hc
    have hd_len : d.length = c.length := Walk.length_map _ _
    have hd_max : ∀ (w : V) (e : G.Walk w w), e.IsCycle → e.length ≤ d.length :=
      fun w e he ↦ hd_len ▸ hmax w e he
    have hd_supp : d.support.toFinset = c.support.toFinset.image φ := by
      ext x
      simp [d, Walk.support_map]
    rw [← hd_supp]
    set I := c.support.toFinset ∩ d.support.toFinset
    by_contra hlt
    push Not at hlt
    rcases (by omega : #I = 0 ∨ #I = 1 ∨ #I = 2) with h0 | h1 | h2
    · exact not_disjoint_of_longest_cycles h2conn hc hd_cyc hmax hd_max
        (Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 h0))
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
      have hxI : x ∈ I := by rw [hx]; exact mem_singleton_self x
      have hxc : x ∈ c.support := List.mem_toFinset.1 (mem_inter.1 hxI).1
      have hxd : x ∈ d.support := List.mem_toFinset.1 (mem_inter.1 hxI).2
      refine not_inter_eq_singleton_of_longest_cycles h2conn (hc.rotate hxc) (hd_cyc.rotate hxd)
        (fun w e he ↦ by simpa [Walk.length_rotate] using hmax w e he)
        (fun w e he ↦ by simpa [Walk.length_rotate] using hd_max w e he) fun z hzc hzd ↦ ?_
      have hzI : z ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 (by simpa [Walk.mem_support_rotate_iff]
        using hzc), List.mem_toFinset.2 (by simpa [Walk.mem_support_rotate_iff] using hzd)⟩
      rw [hx, mem_singleton] at hzI
      exact hzI
    · obtain ⟨x, y, hxy, hI⟩ := Finset.card_eq_two.1 h2
      have hxI : x ∈ I := by rw [hI]; simp
      have hyI : y ∈ I := by rw [hI]; simp
      obtain ⟨a, b, ⟨hax, hay⟩, ⟨hbx, hby⟩, hsep⟩ :=
        exists_forall_walk_mem_of_longest_cycles_inter_two hc hd_cyc hmax hd_max
          ⟨List.mem_toFinset.1 (mem_inter.1 hxI).1, List.mem_toFinset.1 (mem_inter.1 hxI).2⟩
          ⟨List.mem_toFinset.1 (mem_inter.1 hyI).1, List.mem_toFinset.1 (mem_inter.1 hyI).2⟩
          hxy fun w hwc hwd ↦ by
            have hwI : w ∈ I := mem_inter.2 ⟨List.mem_toFinset.2 hwc, List.mem_toFinset.2 hwd⟩
            rw [hI] at hwI
            simpa using hwI
      obtain ⟨q, hq⟩ := hvt.exists_walk_avoiding_pair hG (fun w ↦ hd w ▸ h3d) hax hay hbx hby
      obtain ⟨w, hw, hwxy⟩ := hsep q
      exact hwxy.elim (hq w hw).1 (hq w hw).2
  rwa [hcard, ← sq] at hbound

end SimpleGraph




