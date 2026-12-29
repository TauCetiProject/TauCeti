/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.IncidenceGraph
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# Symmetric designs and bipartite distance-regular graphs of diameter three

In the incidence graph of a `2`-`(v, k, ℓ)` design, two distinct points are at distance `2`, since
they lie on `ℓ > 0` common blocks, and a point and a block not through it are at distance `3`. For
a symmetric design the dual design has the same parameters, so two distinct blocks are at
distance `2` as well. Counting the neighbours of a vertex by their distance to another vertex then
shows that the incidence graph of a symmetric `2`-`(v, k, ℓ)` design is distance-regular of
diameter `3`, with intersection array `{k, k - 1, k - ℓ; 1, ℓ, k}`.

Conversely, let `G` be a distance-regular graph of diameter `3` whose vertices are coloured with two
colours, and call the vertices of one colour points and those of the other blocks. Every vertex has
`b_0` neighbours, all of the other colour. Two distinct points are at even distance, hence at
distance `2`, and have `c_2 > 0` common neighbours. A point and a block at distance `3` exist, so
no block contains all points. Hence the points and the blocks, with adjacency as incidence, form a
symmetric `2`-`(v, b_0, c_2)` design. Together the two directions characterize symmetric designs by
their incidence graphs.

## Main results

* `TauCeti.Design.IsSymmetricDesign.isDistanceRegular_incidenceGraph`: the incidence graph of a
  symmetric design is distance-regular of diameter `3` with intersection array
  `{k, k - 1, k - ℓ; 1, ℓ, k}`.
* `SimpleGraph.IsDistanceRegular.isSymmetricDesign`: the colour classes of a `Bool`-coloured
  distance-regular graph of diameter `3` form a symmetric `2`-`(v, b_0, c_2)` design.
* `TauCeti.Design.isSymmetricDesign_iff_isDistanceRegular_incidenceGraph`: a relation is a symmetric
  design exactly when its incidence graph is distance-regular of diameter `3`.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 5.10.3, p. 96.

The statements of the two directions are those of B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/AssociationSchemesAndDistanceRegularGraphs/GeneralizedPolygons.lean`, where they are not
proved.
-/

public section

open Finset SimpleGraph

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-- Every point of a symmetric design lies on `k` blocks. -/
private theorem IsSymmetricDesign.card_filter_inc [Fintype L] [DecidableRel inc]
    (h : IsSymmetricDesign inc v k ℓ) (q : P) :
    #{l | inc q l} = k := by
  have := h.toIsTwoDesign.card_blocks_through_eq_replication q
  rwa [h.replication_eq, Nat.card_eq_fintype_card, Fintype.card_subtype] at this

/-- The distance from a point `p` to a block `l` in the incidence graph of a `2`-design. -/
private theorem IsTwoDesign.dist_incidenceGraph_inl_inr_eq_ite [DecidableRel inc]
    (h : IsTwoDesign inc v k ℓ) (p : P) (l : L) :
    (incidenceGraph inc).dist (.inl p) (.inr l) = if inc p l then 1 else 3 := by
  split_ifs with hpl
  · exact dist_eq_one_iff_adj.2 ((incidenceGraph_adj_inl_inr p l).2 hpl)
  · exact h.dist_incidenceGraph_inl_inr hpl

section Counts

variable [Fintype P] [Fintype L] [DecidableRel inc]

/-- The neighbours of a point in the incidence graph are the blocks through it. -/
private theorem card_adj_inl_filter (q : P) (f : P ⊕ L → Prop) [DecidablePred f] :
    #{z | (incidenceGraph inc).Adj (.inl q) z ∧ f z} = #{l | inc q l ∧ f (.inr l)} := by
  symm
  rw [← card_map (Function.Embedding.inr : L ↪ P ⊕ L)]
  congr 1
  ext (p | l) <;> simp

/-- The intersection numbers `{k, k - 1, k - ℓ; 1, ℓ, k}` of the incidence graph of a symmetric
`2`-`(v, k, ℓ)` design: `arrayCount k ℓ d j` neighbours at distance `j` from `x` of a vertex at
distance `d` from `x`. -/
private def arrayCount (k ℓ : ℕ) : ℕ → ℕ → ℕ
  | 0, 1 => k
  | 1, 0 => 1
  | 1, 2 => k - 1
  | 2, 1 => ℓ
  | 2, 3 => k - ℓ
  | 3, 2 => k
  | _, _ => 0

/-- The counts from a point `q` with respect to a point `p`. -/
private theorem IsSymmetricDesign.card_adj_inl_dist_inl (h : IsSymmetricDesign inc v k ℓ)
    (p q : P) (j : ℕ) :
    #{z | (incidenceGraph inc).Adj (.inl q) z ∧ (incidenceGraph inc).dist (.inl p) z = j} =
      arrayCount k ℓ ((incidenceGraph inc).dist (.inl p) (.inl q)) j := by
  rw [card_adj_inl_filter]
  simp only [h.toIsTwoDesign.dist_incidenceGraph_inl_inr_eq_ite]
  rcases eq_or_ne p q with rfl | hpq
  · rw [dist_self]
    rcases j with _ | _ | j <;> simp +contextual [arrayCount, h.card_filter_inc, ite_eq_iff]
  rw [h.toIsTwoDesign.dist_incidenceGraph_inl_inl hpq]
  have h1 : #{l | inc q l ∧ inc p l} = ℓ := by
    have := h.card_pair p q hpq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    simpa only [and_comm] using this
  have h3 : #{l | inc q l ∧ ¬inc p l} = k - ℓ := by
    have := card_filter_add_card_filter_not (s := {l | inc q l}) (inc p)
    rw [filter_filter, filter_filter, h.card_filter_inc q, h1] at this
    omega
  rcases j with _ | _ | _ | _ | j <;> simp +contextual [arrayCount, h1, h3, ite_eq_iff]

/-- The counts from a point `q` with respect to a block `m`. -/
private theorem IsSymmetricDesign.card_adj_inl_dist_inr (h : IsSymmetricDesign inc v k ℓ)
    (m : L) (q : P) (j : ℕ) :
    #{z | (incidenceGraph inc).Adj (.inl q) z ∧ (incidenceGraph inc).dist (.inr m) z = j} =
      arrayCount k ℓ ((incidenceGraph inc).dist (.inr m) (.inl q)) j := by
  classical
  rw [card_adj_inl_filter, dist_comm, h.toIsTwoDesign.dist_incidenceGraph_inl_inr_eq_ite]
  have hd (l : L) : (incidenceGraph inc).dist (.inr m) (.inr l) = if m = l then 0 else 2 := by
    split_ifs with hml
    · rw [hml, dist_self]
    · exact h.dist_incidenceGraph_inr_inr hml
  simp only [hd]
  have hsplit := card_filter_add_card_filter_not (s := {l | inc q l}) (m = ·)
  rw [filter_filter, filter_filter, h.card_filter_inc q] at hsplit
  by_cases hqm : inc q m
  · have h0 : #{l | inc q l ∧ m = l} = 1 := by
      rw [card_eq_one]
      refine ⟨m, ?_⟩
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨_, hl⟩ ↦ hl.symm, fun hl ↦ ⟨hl ▸ hqm, hl.symm⟩⟩
    rcases j with _ | _ | _ | j <;> simp +contextual [arrayCount, hqm, ite_eq_iff] <;> omega
  · have h0 : #{l | inc q l ∧ m = l} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro l - ⟨hl, rfl⟩
      exact hqm hl
    have h2 : #{l | inc q l ∧ ¬m = l} = k := by omega
    have hne (l : L) (hl : inc q l) : m ≠ l := fun e ↦ hqm (e ▸ hl)
    rcases j with _ | _ | _ | j <;> simp +contextual [arrayCount, hqm, ite_eq_iff, h2, hne]

/-- The counts from a point `q`. -/
private theorem IsSymmetricDesign.card_adj_inl_dist (h : IsSymmetricDesign inc v k ℓ)
    (x : P ⊕ L) (q : P) (j : ℕ) :
    #{z | (incidenceGraph inc).Adj (.inl q) z ∧ (incidenceGraph inc).dist x z = j} =
      arrayCount k ℓ ((incidenceGraph inc).dist x (.inl q)) j := by
  rcases x with p | m
  · exact h.card_adj_inl_dist_inl p q j
  · exact h.card_adj_inl_dist_inr m q j

/-- The number of neighbours of `y` at distance `j` from `x` depends only on `j` and on the
distance from `x` to `y`. -/
private theorem IsSymmetricDesign.card_adj_dist (h : IsSymmetricDesign inc v k ℓ)
    (x y : P ⊕ L) (j : ℕ) :
    #{z | (incidenceGraph inc).Adj y z ∧ (incidenceGraph inc).dist x z = j} =
      arrayCount k ℓ ((incidenceGraph inc).dist x y) j := by
  rcases y with q | l
  · exact h.card_adj_inl_dist x q j
  -- a block of `inc` is a point of the dual design `flip inc`
  let : DecidableRel (_root_.flip inc) := fun l p ↦ inferInstanceAs (Decidable (inc p l))
  have key := (incidenceGraphFlipIso inc).card_filter_adj_dist_eq
    ((incidenceGraphFlipIso inc).symm x) (.inl l) (· = j)
  have hd := (incidenceGraphFlipIso inc).dist_eq ((incidenceGraphFlipIso inc).symm x) (.inl l)
  rw [RelIso.apply_symm_apply, incidenceGraphFlipIso_inl] at key hd
  rw [hd]
  convert key.symm using 2
  exact (h.flip.card_adj_inl_dist _ l j).symm

end Counts

/-- In the incidence graph of a symmetric design, any two vertices are at distance at most `3`. -/
private theorem IsSymmetricDesign.dist_incidenceGraph_le (h : IsSymmetricDesign inc v k ℓ)
    (x y : P ⊕ L) : (incidenceGraph inc).dist x y ≤ 3 := by
  classical
  have hpl (p : P) (l : L) : (incidenceGraph inc).dist (.inl p) (.inr l) ≤ 3 := by
    rw [h.toIsTwoDesign.dist_incidenceGraph_inl_inr_eq_ite]
    split_ifs <;> omega
  rcases x with p | l <;> rcases y with q | m
  · rcases eq_or_ne p q with rfl | hpq
    · simp
    · rw [h.toIsTwoDesign.dist_incidenceGraph_inl_inl hpq]; omega
  · exact hpl p m
  · exact dist_comm (G := incidenceGraph inc) ▸ hpl q l
  · rcases eq_or_ne l m with rfl | hlm
    · simp
    · rw [h.dist_incidenceGraph_inr_inr hlm]; omega

/-- **Incidence graphs of symmetric designs.** The incidence graph of a symmetric
`2`-`(v, k, ℓ)` design is distance-regular of diameter `3`, with intersection array
`{k, k - 1, k - ℓ; 1, ℓ, k}`. -/
theorem IsSymmetricDesign.isDistanceRegular_incidenceGraph [Fintype P] [Fintype L]
    [DecidableRel inc] (h : IsSymmetricDesign inc v k ℓ) :
    IsDistanceRegular (incidenceGraph inc) ∧ (incidenceGraph inc).diam = 3 ∧
      (incidenceGraph inc).intersectionB 0 = k ∧
      (incidenceGraph inc).intersectionB 1 = k - 1 ∧
      (incidenceGraph inc).intersectionB 2 = k - ℓ ∧
      (incidenceGraph inc).intersectionC 2 = ℓ ∧
      (incidenceGraph inc).intersectionC 3 = k := by
  have hdr : IsDistanceRegular (incidenceGraph inc) :=
    isDistanceRegular_iff_card_adj_dist_eq.2 ⟨h.toIsTwoDesign.connected_incidenceGraph,
      fun x y x' y' hd j ↦ by rw [h.card_adj_dist, h.card_adj_dist, hd]⟩
  have hval (x y : P ⊕ L) (j : ℕ) :
      (incidenceGraph inc).intersectionCount ((incidenceGraph inc).dist x y) j =
        arrayCount k ℓ ((incidenceGraph inc).dist x y) j := by
    rw [← hdr.card_adj_dist_eq_intersectionCount, h.card_adj_dist]
  -- vertices at distances `0`, `1`, `2` and `3` from a point `p`
  have := h.toIsTwoDesign.nontrivial_points
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  obtain ⟨l, hl⟩ := h.flip.toIsTwoDesign.exists_inc p
  obtain ⟨m, hm⟩ := h.flip.toIsTwoDesign.exists_not_inc p
  have h0 := hval (.inl p) (.inl p)
  have h1 := hval (.inl p) (.inr l)
  have h2 := hval (.inl p) (.inl q)
  have h3 := hval (.inl p) (.inr m)
  rw [dist_self] at h0
  rw [dist_eq_one_iff_adj.2 ((incidenceGraph_adj_inl_inr p l).2 hl)] at h1
  rw [h.toIsTwoDesign.dist_incidenceGraph_inl_inl hpq] at h2
  rw [h.toIsTwoDesign.dist_incidenceGraph_inl_inr hm] at h3
  refine ⟨hdr, le_antisymm ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := (incidenceGraph inc).exists_dist_eq_diam
    exact hxy ▸ h.dist_incidenceGraph_le x y
  · exact (h.toIsTwoDesign.dist_incidenceGraph_inl_inr hm).symm.le.trans
      (dist_le_diam hdr.ediam_ne_top)
  · rw [intersectionB_def, h0]
    simp [arrayCount]
  · rw [intersectionB_def, h1]
    simp [arrayCount]
  · rw [intersectionB_def, h2]
    simp [arrayCount]
  · rw [intersectionC_def, h2]
    simp [arrayCount]
  · rw [intersectionC_def, h3]
    simp [arrayCount]

end TauCeti.Design

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a distance-regular graph with a colouring by `Bool`, a vertex has `b_0` neighbours of the
other colour. -/
private theorem IsDistanceRegular.natCard_adj_coloring (hG : G.IsDistanceRegular)
    (c : G.Coloring Bool) {b : Bool} {x : V} (hx : c x ≠ b) :
    Nat.card {y : {y // c y = b} // G.Adj x y} = G.intersectionB 0 := by
  have hb {y : V} (hy : G.Adj x y) : c y = b := by
    have h : c x ≠ c y := c.valid hy
    exact (Bool.eq_not.2 h.symm).trans (Bool.eq_not.2 hx.symm).symm
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype hb), Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree,
    hG.isRegularOfDegree]

/-- In a distance-regular graph of diameter `3` with a colouring by `Bool`, two distinct vertices
`x` and `y` of the same colour have `c_2` common neighbours, all of the other colour. -/
private theorem IsDistanceRegular.natCard_adj_adj_coloring (hG : G.IsDistanceRegular)
    (hd : G.diam = 3) (c : G.Coloring Bool) {b : Bool} {x y : V} (hx : c x ≠ b) (hy : c y ≠ b)
    (hxy : x ≠ y) :
    Nat.card {z : {z // c z = b} // G.Adj x z ∧ G.Adj y z} = G.intersectionC 2 := by
  have hr := hG.connected.preconnected x y
  have hb {z : V} (hz : G.Adj x z ∧ G.Adj y z) : c z = b := by
    have h : c x ≠ c z := c.valid hz.1
    exact (Bool.eq_not.2 h.symm).trans (Bool.eq_not.2 hx.symm).symm
  -- the distance is even, positive and at most `3`
  have hdist : G.dist x y = 2 := by
    have h0 : G.dist x y ≠ 0 := fun h ↦ hxy (hr.dist_eq_zero_iff.1 h)
    have hle := dist_le_diam hG.ediam_ne_top (u := x) (v := y)
    obtain ⟨n, hn⟩ := (c.even_dist_iff hr).2 (by grind)
    omega
  have hc := hG.card_adj_dist_eq_sub_one_eq_intersectionC x y
  rw [hdist] at hc
  rw [← hc, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype hb), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact congrArg card (filter_congr fun z _ ↦ by simp [dist_eq_one_iff_adj, and_comm])

/-- **Bipartite distance-regular graphs of diameter three are symmetric designs.** For a colouring
by `Bool` of a distance-regular graph of diameter `3`, the vertices of colour `false` as points and
those of colour `true` as blocks, with adjacency as incidence, form a symmetric
`2`-`(v, b_0, c_2)` design, where `v` is the number of points. -/
theorem IsDistanceRegular.isSymmetricDesign (hG : G.IsDistanceRegular) (hd : G.diam = 3)
    (c : G.Coloring Bool) :
    TauCeti.Design.IsSymmetricDesign
      (fun (p : {x // c x = false}) (l : {x // c x = true}) ↦ G.Adj p l)
      (Fintype.card {x // c x = false}) (G.intersectionB 0) (G.intersectionC 2) := by
  -- two vertices at distance `3` have different colours
  obtain ⟨p, l, hpl⟩ : ∃ (p : {x // c x = false}) (l : {x // c x = true}), G.dist p l = 3 := by
    have := hG.connected.nonempty
    obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam hd.ge
    have hodd : ¬Even (G.dist x y) := by rw [hxy]; decide
    rw [c.even_dist_iff (hG.connected.preconnected x y)] at hodd
    cases hx : c x <;> cases hy : c y <;> simp only [hx, hy, not_true_eq_false] at hodd
    · exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩
    · exact ⟨⟨y, hy⟩, ⟨x, hx⟩, dist_comm.trans hxy⟩
  have hblock (m : {x // c x = true}) :
      Nat.card {q : {x // c x = false} // G.Adj q m} = G.intersectionB 0 := by
    simpa only [G.adj_comm] using
      hG.natCard_adj_coloring c (b := false) (x := m) (by simp [m.property])
  have h2 : TauCeti.Design.IsTwoDesign
      (fun (p : {x // c x = false}) (l : {x // c x = true}) ↦ G.Adj p l)
      (Fintype.card {x // c x = false}) (G.intersectionB 0) (G.intersectionC 2) := by
    refine ⟨Nat.card_eq_fintype_card, hblock, fun q r hqr ↦ hG.natCard_adj_adj_coloring hd c
      (by simp [q.property]) (by simp [r.property]) (Subtype.coe_ne_coe.2 hqr), ?_, ?_,
      intersectionC_pos two_ne_zero (by omega)⟩
    · -- a vertex next to `p` on a geodesic from `p` to `l` has two neighbours on it
      obtain ⟨u, hpu, hul⟩ := exists_adj_dist_eq hpl
      obtain ⟨w, huw, hwl⟩ := exists_adj_dist_eq hul
      rw [← hG.isRegularOfDegree u, ← card_neighborFinset_eq_degree, Nat.succ_le_iff, one_lt_card]
      refine ⟨p, by simpa using hpu.symm, w, by simpa using huw, ?_⟩
      rintro rfl
      omega
    · -- the block `l` misses the point `p`
      rw [← hblock l, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := p) fun h ↦ by
        rw [dist_eq_one_iff_adj.2 h] at hpl
        omega
  exact h2.isSymmetricDesign_iff.2 <| (h2.card_blocks_through_eq_replication p).symm.trans <|
    hG.natCard_adj_coloring c (by simp [p.property])

end SimpleGraph

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-- **Symmetric designs are the bipartite distance-regular graphs of diameter three.** A relation
`inc` is a symmetric `2`-`(v, k, ℓ)` design exactly when its incidence graph is distance-regular of
diameter `3` with `b_0 = k` and `c_2 = ℓ`, and there are `v` points. -/
theorem isSymmetricDesign_iff_isDistanceRegular_incidenceGraph [Fintype P] [Fintype L]
    [DecidableRel inc] :
    IsSymmetricDesign inc v k ℓ ↔
      IsDistanceRegular (incidenceGraph inc) ∧ (incidenceGraph inc).diam = 3 ∧
        Fintype.card P = v ∧ (incidenceGraph inc).intersectionB 0 = k ∧
          (incidenceGraph inc).intersectionC 2 = ℓ := by
  constructor
  · intro h
    obtain ⟨hG, hd, hb, -, -, hc, -⟩ := h.isDistanceRegular_incidenceGraph
    exact ⟨hG, hd, Nat.card_eq_fintype_card.symm.trans h.card_points, hb, hc⟩
  · rintro ⟨hG, hd, rfl, rfl, rfl⟩
    -- colour the points `false` and the blocks `true`
    let c : (incidenceGraph inc).Coloring Bool := Coloring.mk Sum.isRight fun {x y} hxy ↦ by
      rcases x with p | l <;> rcases y with q | m <;> simp_all
    let e : P ≃ {x // c x = false} := Equiv.ofBijective (fun p ↦ ⟨.inl p, rfl⟩)
      ⟨fun p q h ↦ Sum.inl.inj (congrArg Subtype.val h),
        by rintro ⟨p | l, h⟩ <;> [exact ⟨p, rfl⟩; cases h]⟩
    let f : L ≃ {x // c x = true} := Equiv.ofBijective (fun l ↦ ⟨.inr l, rfl⟩)
      ⟨fun l m h ↦ Sum.inr.inj (congrArg Subtype.val h),
        by rintro ⟨p | l, h⟩ <;> [cases h; exact ⟨l, rfl⟩]⟩
    rw [Fintype.card_congr e]
    exact (isSymmetricDesign_congr e f fun p l ↦ (incidenceGraph_adj_inl_inr p l).symm).2
      (hG.isSymmetricDesign hd c)

end TauCeti.Design
