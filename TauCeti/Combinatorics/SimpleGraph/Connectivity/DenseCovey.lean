/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Covey
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Combinatorics.SimpleGraph.Diam
import TauCeti.Combinatorics.SimpleGraph.DominatingSet
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Large complete minors in dense graphs

A graph on at most `2 * d` vertices whose degrees are at least `d` has a complete minor on `s`
vertices for every `s ≤ d / (10 * √(log d))`, once `d` is large. This is the main step in the proof
by Alon, Krivelevich and Sudakov that average degree of order `s * √(log s)` forces a complete minor
on `s` vertices, a theorem of Kostochka and of Thomason. In a graph that is minimal among the
minors with at least `d` times as many edges as vertices, the neighbourhood of a vertex of least
degree induces such a dense graph.

The minor is given as a covey, a family of pairwise disjoint connected sets any two of which are
joined by an edge. First restrict to a set `U` of vertices whose induced graph stays connected, with
degrees at least `d / 3`, whenever fewer than `d / 3` vertices are deleted. Then choose the members
one after another in the part of `U` not yet used. Each of them contains a small set dominating
almost all vertices, chosen so that it is joined to all earlier members. This set has at most six
components, and distances are at most `14`, so 65 further vertices make it connected.

## Main results

* `SimpleGraph.exists_finset_forall_connected_induce_sdiff`: a dense graph has a robustly connected
  dense induced subgraph.
* `SimpleGraph.eventually_exists_isCovey_card_eq`: large complete minors in dense graphs.

## References

* N. Alon, M. Krivelevich and B. Sudakov, *Complete minors and average degree: a short proof*,
  J. Graph Theory 103 (2023), 599-602, <https://arxiv.org/abs/2202.08530>, proof of Theorem 1.
-/

public section

open Finset Filter Real

universe u

namespace SimpleGraph

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- If deleting `S` disconnects a graph on at most `2 * d` vertices, then the smaller side `A` of
the separation has no neighbours outside `A ∪ S`, and `2 * #A + #S ≤ 2 * d`. -/
private theorem exists_small_side [DecidableEq V] {d : ℝ} (hV : Fintype.card V ≤ 2 * d)
    {S : Finset V} (hne : (univ \ S).Nonempty)
    (hS : ¬(G.induce ((univ \ S : Finset V) : Set V)).Connected) :
    ∃ A : Finset V, A.Nonempty ∧ 2 * #A + #S ≤ 2 * d ∧
      ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S := by
  have hpre : ¬(G.induce ((univ \ S : Finset V) : Set V)).Preconnected := fun h ↦
    hS ((connected_iff _).mpr ⟨h, hne.coe_sort⟩)
  obtain ⟨L, R, hL, hR, hLR, hc⟩ := not_preconnected_induce_iff_exists_split.mp hpre
  lift L to Finset V using Set.toFinite L
  lift R to Finset V using Set.toFinite R
  rw [← coe_union, coe_inj] at hLR
  have hdis : Disjoint L R := disjoint_coe.mp hc.disjoint
  have hcard : #L + #R + #S = Fintype.card V := by
    rw [← card_union_of_disjoint hdis, ← hLR, card_sdiff_add_card_eq_card (subset_univ S),
      card_univ]
  have hmem (y : V) : y ∈ L ∨ y ∈ R ∨ y ∈ S := by
    have := Finset.ext_iff.mp hLR y
    rw [mem_union, Finset.mem_sdiff] at this
    have := mem_univ y
    tauto
  obtain h | h := le_total #L #R
  · refine ⟨L, by simpa using hL, le_trans ?_ hV, fun x hx y hxy ↦ ?_⟩
    · exact_mod_cast (show 2 * #L + #S ≤ Fintype.card V by lia)
    · have : y ∉ R := fun hy ↦ (hc (mem_coe.mpr hx) (mem_coe.mpr hy)).2 hxy
      have := hmem y
      tauto
  · refine ⟨R, by simpa using hR, le_trans ?_ hV, fun x hx y hxy ↦ ?_⟩
    · exact_mod_cast (show 2 * #R + #S ≤ Fintype.card V by lia)
    · have : y ∉ L := fun hy ↦ (hc (mem_coe.mpr hy) (mem_coe.mpr hx)).2 hxy.symm
      have := hmem y
      tauto

/-- A graph on at most `2 * d` vertices with degrees at least `d` has a set `U` of vertices inducing
a subgraph with degrees at least `2 * d / 3` that stays connected when fewer than `d / 3` vertices
are deleted. If the whole graph does not have this property, then `U` is the smaller side of a
separation by fewer than `d / 3` vertices, and any two vertices of `U` have many common neighbours
in `U`. -/
theorem exists_finset_forall_connected_induce_sdiff [Nonempty V] [DecidableRel G.Adj]
    [DecidableEq V] {d : ℝ} (hV : Fintype.card V ≤ 2 * d) (hdeg : ∀ v, d ≤ G.degree v) :
    ∃ U : Finset V, (∀ x ∈ U, 2 * d / 3 ≤ #{y ∈ U | G.Adj x y}) ∧
      ∀ S : Finset V, #S < d / 3 → (G.induce ((U \ S : Finset V) : Set V)).Connected := by
  have hd : 0 < d := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    linarith
  by_cases h : ∀ S : Finset V, #S < d / 3 → (G.induce ((univ \ S : Finset V) : Set V)).Connected
  · refine ⟨univ, fun x _ ↦ ?_, h⟩
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    linarith [hdeg x]
  push Not at h
  obtain ⟨S, hS, hconn⟩ := h
  have hne : (univ \ S).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [← card_pos, card_sdiff_of_subset (subset_univ S), card_univ, Nat.sub_pos_iff_lt]
    have h1 : (G.degree v : ℝ) < Fintype.card V := by exact_mod_cast G.degree_lt_card_verts v
    have h2 := hdeg v
    exact_mod_cast (show (#S : ℝ) < Fintype.card V by linarith)
  obtain ⟨A, ⟨a, ha⟩, hA, hadj⟩ := exists_small_side hV hne hconn
  have hdegA (x : V) (hx : x ∈ A) : d - #S ≤ #{y ∈ A | G.Adj x y} := by
    have h1 : G.neighborFinset x ⊆ {y ∈ A | G.Adj x y} ∪ S := fun y hy ↦ by
      have := hadj x hx y ((G.mem_neighborFinset x y).mp hy)
      simp_all
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at h2
    have h3 : (G.degree x : ℝ) ≤ #{y ∈ A | G.Adj x y} + #S := by exact_mod_cast h2
    linarith [hdeg x]
  refine ⟨A, fun x hx ↦ by linarith [hdegA x hx], fun S' hS' ↦
    connected_induce_sdiff_of_card_add_card_lt ⟨a, ha⟩ fun x hx ↦ ?_⟩
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  linarith [hdegA x hx]

/-- The state of the construction: a covey whose members have at most `k` vertices, and such that at
most `K` vertices of `U` outside the covey have no neighbour in any given member. -/
private structure IsDenseCovey (G : SimpleGraph V) (U : Finset V) (k K : ℝ)
    (𝒞 : Finset (Set V)) : Prop where
  /-- The family is a covey. -/
  isCovey : G.IsCovey 𝒞
  /-- Each member has at most `k` vertices. -/
  ncard_le ⦃B : Set V⦄ : B ∈ 𝒞 → B.ncard ≤ k
  /-- Few vertices of `U` outside the covey have no neighbour in a given member. -/
  ncard_nonadj_le ⦃B : Set V⦄ : B ∈ 𝒞 →
    {x | x ∈ U ∧ (∀ C ∈ 𝒞, x ∉ C) ∧ ∀ b ∈ B, ¬G.Adj x b}.ncard ≤ K

omit [Fintype V] in
/-- A connected set that is disjoint from the members, joined to each of them, of at most `k`
vertices and with a neighbour of all but at most `K` of the remaining vertices can be added. -/
private theorem IsDenseCovey.cons [Finite V] [DecidableEq (Set V)] {U : Finset V} {k K : ℝ}
    {𝒞 : Finset (Set V)} {D : Set V} (h𝒞 : IsDenseCovey G U k K 𝒞)
    (hD : (G.induce D).Connected) (hdis : ∀ B ∈ 𝒞, Disjoint D B)
    (hadj : ∀ B ∈ 𝒞, ∃ x ∈ D, ∃ y ∈ B, G.Adj x y) (hk : D.ncard ≤ k)
    (hK : {x | x ∈ U ∧ (∀ C ∈ 𝒞, x ∉ C) ∧ ∀ b ∈ D, ¬G.Adj x b}.ncard ≤ K) :
    IsDenseCovey G U k K (insert D 𝒞) where
  isCovey := h𝒞.isCovey.insert hD hdis hadj
  ncard_le := by simpa using ⟨hk, h𝒞.ncard_le⟩
  ncard_nonadj_le B hB := by
    have hmono : {x | x ∈ U ∧ (∀ C ∈ insert D 𝒞, x ∉ C) ∧ ∀ b ∈ B, ¬G.Adj x b}.ncard ≤
        {x | x ∈ U ∧ (∀ C ∈ 𝒞, x ∉ C) ∧ ∀ b ∈ B, ¬G.Adj x b}.ncard :=
      Set.ncard_le_ncard fun x hx ↦
        ⟨hx.1, fun C hC ↦ hx.2.1 C (mem_insert_of_mem hC), hx.2.2⟩
    refine (Nat.cast_le.mpr hmono).trans ?_
    obtain rfl | hB := mem_insert.mp hB
    · exact hK
    · exact h𝒞.ncard_nonadj_le hB

/-- The union of sets of at most `k` vertices has at most `k` times as many vertices as there are
sets. -/
private theorem card_filter_exists_mem_le {k : ℝ} {𝒞 : Finset (Set V)}
    [DecidablePred fun x ↦ ∃ B ∈ 𝒞, x ∈ B] (h : ∀ B ∈ 𝒞, B.ncard ≤ k) :
    (#{x | ∃ B ∈ 𝒞, x ∈ B} : ℝ) ≤ #𝒞 * k := by
  have h1 : (({x | ∃ B ∈ 𝒞, x ∈ B} : Finset V) : Set V) = ⋃ B ∈ 𝒞, B := by ext; simp
  rw [← Set.ncard_coe_finset, h1, ← nsmul_eq_mul]
  refine (Nat.cast_le.mpr (𝒞.set_ncard_biUnion_le id)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_card_nsmul _ _ _ h

/-- In a graph on at most `2 * d` vertices with degrees at least `d / 3`, distances are at most
`14`. -/
private theorem dist_le_fourteen [DecidableRel G.Adj] {d : ℝ} (hV : Fintype.card V ≤ 2 * d)
    (hdeg : ∀ v, d / 3 ≤ G.degree v) (x y : V) : G.dist x y ≤ 14 := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have h1 := G.dist_div_three_add_one_mul_minDegree_add_one_le_card x y
  have h2 := hdeg v
  rw [← hv] at h2
  by_contra! h
  have h3 : 6 * (G.minDegree + 1) ≤ Fintype.card V :=
    (Nat.mul_le_mul_right _ (by lia)).trans h1
  have h4 : 6 * (G.minDegree + 1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
  linarith

/-- The conclusion of `SimpleGraph.eventually_exists_finset_card_forall_not_adj_le` for one value of
`N`, with its bounds `a`, `k` and `K` for the number of given sets, the size of the dominating set
and the number of vertices it misses. -/
private def HasDominatingSets (N a k K : ℝ) : Prop :=
  ∀ {W : Type u} [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W ≤ N → (∀ v, N / 6 ≤ H.degree v) → ∀ 𝒜 : Finset (Finset W), #𝒜 ≤ a →
      (∀ A ∈ 𝒜, #A ≤ K) → ∃ B : Finset W, B.Nonempty ∧ #B ≤ k ∧ #{v | ∀ b ∈ B, ¬H.Adj v b} ≤ K ∧
        (∀ A ∈ 𝒜, ¬B ⊆ A) ∧ Nat.card (H.induce (B : Set W)).ConnectedComponent ≤ 6

/-- At the cost of 65 more vertices, the dominating set can be taken connected: its at most six
components are joined by five paths with at most 13 inner vertices. -/
private theorem HasDominatingSets.exists_connected {d a k K : ℝ}
    (h : HasDominatingSets.{u} (2 * d) a k K) [DecidableRel G.Adj] (hG : G.Connected)
    (hV : Fintype.card V ≤ 2 * d) (hdeg : ∀ v, d / 3 ≤ G.degree v) {𝒜 : Finset (Finset V)}
    (h𝒜 : #𝒜 ≤ a) (hA : ∀ A ∈ 𝒜, #A ≤ K) :
    ∃ B : Finset V, (G.induce (B : Set V)).Connected ∧ #B ≤ k + 65 ∧
      #{v | ∀ b ∈ B, ¬G.Adj v b} ≤ K ∧ ∀ A ∈ 𝒜, ¬B ⊆ A := by
  have := hG.nonempty
  obtain ⟨B₀, hne, hk, hK, hB₀, hcomp⟩ := h G hV (fun x ↦ by linarith [hdeg x]) 𝒜 h𝒜 hA
  obtain ⟨B, hB₀B, hB, hBcard⟩ :=
    hG.exists_finset_superset_connected_induce (dist_le_fourteen hV hdeg) hne
  refine ⟨B, hB, ?_, le_trans ?_ hK, fun A hA h ↦ hB₀ A hA (hB₀B.trans h)⟩
  · have : (#B : ℝ) ≤ #B₀ + 65 := by exact_mod_cast hBcard.trans (by lia)
    linarith
  · exact_mod_cast card_le_card fun v hv ↦ by
      rw [mem_filter_univ] at hv ⊢
      exact fun b hb ↦ hv b (hB₀B hb)

omit [Fintype V] in
/-- Deleting `S` from the graph induced on `U` lowers a degree by at most `#S`. -/
private theorem card_filter_adj_le_degree_add_card [DecidableEq V] [DecidableRel G.Adj]
    (U S : Finset V) (x : ((U \ S : Finset V) : Set V)) :
    #{y ∈ U | G.Adj x y} ≤ (G.induce ((U \ S : Finset V) : Set V)).degree x + #S := by
  have h1 : {y ∈ U | G.Adj x y} ⊆
      ((G.induce ((U \ S : Finset V) : Set V)).neighborFinset x).map (.subtype _) ∪ S := by
    intro y hy
    by_cases hyS : y ∈ S <;> simp_all
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rwa [card_map, card_neighborFinset_eq_degree] at h2

omit [Fintype V] in
/-- One round of the construction, inside the graph induced on the set `W` of the vertices of `U`
outside the covey. -/
private theorem IsDenseCovey.exists_insert_of_induce [Finite V] {d a k K : ℝ} {U : Finset V}
    (hdom : HasDominatingSets.{u} (2 * d) a k K) {𝒞 : Finset (Set V)} [DecidableEq (Set V)]
    (h𝒞 : IsDenseCovey G U (k + 65) K 𝒞) (hcard : #𝒞 ≤ a) {W : Set V} [Fintype W]
    [DecidableRel (G.induce W).Adj] (hW : ∀ x, x ∈ W ↔ x ∈ U ∧ ∀ B ∈ 𝒞, x ∉ B)
    (hJ : (G.induce W).Connected) (hJcard : Fintype.card W ≤ 2 * d)
    (hJdeg : ∀ x, d / 3 ≤ (G.induce W).degree x) :
    ∃ D ∉ 𝒞, IsDenseCovey G U (k + 65) K (insert D 𝒞) := by
  classical
  obtain ⟨B, hB, hk, hK, h𝒜⟩ := hdom.exists_connected hJ hJcard hJdeg
    (𝒜 := 𝒞.image fun B ↦ ({x : W | ∀ b ∈ B, ¬G.Adj x b} : Finset W))
    ((Nat.cast_le.mpr card_image_le).trans hcard) <| by
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine fun B hB ↦ (Nat.cast_le.mpr ?_).trans (h𝒞.ncard_nonadj_le hB)
      rw [← card_map (.subtype _), ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      exact ⟨((hW y).mp y.property).1, ((hW y).mp y.property).2, by simpa using hy⟩
  have hD : (G.induce (Subtype.val '' (B : Set W))).Connected :=
    ((Embedding.induce W).isoInduceImage _).connected_iff.mp hB
  have hdis : ∀ C ∈ 𝒞, Disjoint (Subtype.val '' (B : Set W)) C := fun C hC ↦ by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩
    exact ((hW x).mp x.property).2 C hC
  refine ⟨Subtype.val '' (B : Set W), fun h ↦ ?_, h𝒞.cons hD hdis (fun C hC ↦ ?_) ?_ ?_⟩
  · exact (Set.nonempty_coe_sort.mp hD.nonempty).ne_empty (disjoint_self.mp (hdis _ h))
  · have := h𝒜 _ (mem_image_of_mem _ hC)
    simp only [Finset.not_subset, mem_filter_univ, not_forall, not_not] at this
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    exact ⟨x, ⟨x, hx, rfl⟩, y, hy, hxy⟩
  · rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  · refine le_trans (Nat.cast_le.mpr ?_) hK
    rw [← card_map (.subtype _), ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard fun x ⟨hxU, hx𝒞, hxB⟩ ↦ ?_
    simp only [coe_map, Set.mem_image, mem_coe, mem_filter_univ]
    exact ⟨⟨x, (hW x).mpr ⟨hxU, hx𝒞⟩⟩, fun b hb ↦ hxB b ⟨b, hb, rfl⟩, rfl⟩

/-- One round of the construction: a covey with few members can be enlarged by one member. -/
private theorem IsDenseCovey.exists_insert {d a k K : ℝ} {U : Finset V} [DecidableEq V]
    [DecidableEq (Set V)] [DecidableRel G.Adj] (hV : Fintype.card V ≤ 2 * d)
    (hU : ∀ x ∈ U, 2 * d / 3 ≤ #{y ∈ U | G.Adj x y})
    (hconn : ∀ S : Finset V, #S < d / 3 → (G.induce ((U \ S : Finset V) : Set V)).Connected)
    (hdom : HasDominatingSets.{u} (2 * d) a k K) {𝒞 : Finset (Set V)}
    (h𝒞 : IsDenseCovey G U (k + 65) K 𝒞) (hcard : #𝒞 ≤ a) (hsmall : #𝒞 * (k + 65) < d / 3) :
    ∃ D ∉ 𝒞, IsDenseCovey G U (k + 65) K (insert D 𝒞) := by
  classical
  have hS := (card_filter_exists_mem_le h𝒞.ncard_le).trans_lt hsmall
  refine h𝒞.exists_insert_of_induce hdom hcard (fun x ↦ by simp) (hconn _ hS)
    ((Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hV) fun x ↦ ?_
  have h : (#{y ∈ U | G.Adj x y} : ℝ) ≤ _ :=
    Nat.cast_le.mpr (card_filter_adj_le_degree_add_card U _ x)
  rw [Nat.cast_add] at h
  linarith [hU x (Finset.mem_sdiff.mp x.property).1]

/-- The sizes fit: `d / (10 * √(log d))` members of at most `3.1 * √(log (2 * d)) + 65` vertices
have at most `d / 3` vertices together, and there are at most `2 * d / √(log (2 * d))` of them. -/
private theorem eventually_bounds : ∀ᶠ d : ℝ in atTop,
    0 < √(log (2 * d)) ∧
      d / (10 * √(log d)) * (3.1 * √(log (2 * d)) + 65) ≤ d / 3 ∧
      d / (10 * √(log d)) ≤ 2 * d / √(log (2 * d)) := by
  have hr : Tendsto (fun N ↦ √(log N)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_log_atTop
  filter_upwards [hr.eventually_ge_atTop 300, eventually_gt_atTop 1] with d hd hd1
  have hd0 : 0 < d := by linarith
  have hlog : √(log (2 * d)) ≤ √(log d) + 1 := by
    rw [sqrt_le_left (by positivity), log_mul (by norm_num) hd0.ne']
    nlinarith [sq_sqrt (log_nonneg hd1.le), log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hpos : √(log d) ≤ √(log (2 * d)) := sqrt_le_sqrt (log_le_log hd0 (by linarith))
  refine ⟨by linarith, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- **Complete minors of dense graphs** (Alon, Krivelevich and Sudakov, in the proof of Theorem 1).
For all large `d`, a graph with at least one and at most `2 * d` vertices whose degrees are at least
`d` has a covey with `s` members, that is, a complete minor on `s` vertices, for every
`s ≤ d / (10 * √(log d))`. The threshold for `d` does not depend on the graph. -/
theorem eventually_exists_isCovey_card_eq :
    ∀ᶠ d : ℝ in atTop, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V ≤ 2 * d → (∀ v, d ≤ G.degree v) →
      ∀ s : ℕ, s ≤ d / (10 * √(log d)) → ∃ 𝒞, G.IsCovey 𝒞 ∧ #𝒞 = s := by
  have hlim : Tendsto (fun d : ℝ ↦ 2 * d) atTop atTop := tendsto_id.const_mul_atTop two_pos
  filter_upwards [hlim.eventually eventually_exists_finset_card_forall_not_adj_le.{u},
    eventually_bounds] with d hdom ⟨hr, hsmall, hcard⟩ V _ _ G _ hV hdeg s hs
  classical
  obtain ⟨U, hU, hconn⟩ := exists_finset_forall_connected_induce_sdiff hV hdeg
  have hdom : HasDominatingSets.{u} (2 * d) _ _ _ := hdom
  generalize 2 * d * exp (-√(log (2 * d)) / 3) = K at hdom
  generalize 2 * d / √(log (2 * d)) = a at hdom hcard
  suffices H : ∀ t ≤ s, ∃ 𝒞, IsDenseCovey G U (3.1 * √(log (2 * d)) + 65) K 𝒞 ∧ #𝒞 = t by
    obtain ⟨𝒞, h𝒞, hc⟩ := H s le_rfl
    exact ⟨𝒞, h𝒞.isCovey, hc⟩
  intro t
  induction t with
  | zero => exact fun _ ↦ ⟨∅, ⟨.empty, by simp, by simp⟩, rfl⟩
  | succ t ih =>
    intro hts
    obtain ⟨𝒞, h𝒞, rfl⟩ := ih (by lia)
    have hlt : (#𝒞 : ℝ) < d / (10 * √(log d)) :=
      lt_of_lt_of_le (by exact_mod_cast hts) hs
    obtain ⟨D, hD, h⟩ := h𝒞.exists_insert hV (by convert hU) (by convert hconn) hdom
      (hlt.le.trans hcard) ((mul_lt_mul_of_pos_right hlt (by positivity)).trans_le hsmall)
    exact ⟨_, h, card_insert_of_notMem hD⟩

end SimpleGraph
