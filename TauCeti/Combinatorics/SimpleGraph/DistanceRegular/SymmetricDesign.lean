/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.IncidenceGraph
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic

/-!
# Incidence graphs of symmetric designs are distance-regular

In the incidence graph of a `2`-`(v, k, ℓ)` design, two distinct points are at distance `2`, since
they lie on `ℓ > 0` common blocks, and a point and a block not through it are at distance `3`. For
a symmetric design the dual design has the same parameters, so two distinct blocks are at
distance `2` as well. Counting the neighbours of a vertex by their distance to another vertex then
shows that the incidence graph of a symmetric `2`-`(v, k, ℓ)` design is distance-regular of
diameter `3`, with intersection array `{k, k - 1, k - ℓ; 1, ℓ, k}`.

## Main results

* `TauCeti.Design.IsTwoDesign.nontrivial_points`, `TauCeti.Design.IsTwoDesign.exists_inc_inc`,
  `TauCeti.Design.IsTwoDesign.exists_inc`, `TauCeti.Design.IsTwoDesign.exists_not_inc`: a
  `2`-design has two points, any two points lie on a common block, and every block has a point
  and misses a point.
* `TauCeti.Design.IsTwoDesign.dist_incidenceGraph_inl_inl`: two distinct points of a `2`-design
  are at distance `2`.
* `TauCeti.Design.IsTwoDesign.dist_incidenceGraph_inl_inr`: a point and a block not through it are
  at distance `3`.
* `TauCeti.Design.IsSymmetricDesign.dist_incidenceGraph_inr_inr`: two distinct blocks of a
  symmetric design are at distance `2`.
* `TauCeti.Design.IsTwoDesign.connected_incidenceGraph`: the incidence graph of a `2`-design is
  connected.
* `TauCeti.Design.IsSymmetricDesign.isDistanceRegular_incidenceGraph`: the incidence graph of a
  symmetric design is distance-regular of diameter `3` with intersection array
  `{k, k - 1, k - ℓ; 1, ℓ, k}`.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 5.10.3, p. 96.

The statement is that of B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/AssociationSchemesAndDistanceRegularGraphs/GeneralizedPolygons.lean`, where it is not
proved.
-/

public section

open Finset SimpleGraph

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-- A `2`-design has at least two points. -/
theorem IsTwoDesign.nontrivial_points (h : IsTwoDesign inc v k ℓ) : Nontrivial P := by
  have := h.finite_points
  rw [← Finite.one_lt_card_iff_nontrivial, h.card_points]
  have := h.two_le
  have := h.lt_card
  omega

/-- Any two points of a `2`-design have a common block. -/
theorem IsTwoDesign.exists_inc_inc (h : IsTwoDesign inc v k ℓ) (p q : P) :
    ∃ l, inc p l ∧ inc q l := by
  wlog hpq : p ≠ q generalizing p q with H
  · -- a point lies on the common block of itself and another point
    obtain rfl := not_not.1 hpq
    have := h.nontrivial_points
    obtain ⟨q', hq'⟩ := exists_ne p
    obtain ⟨l, hl, -⟩ := H p q' hq'.symm
    exact ⟨l, hl, hl⟩
  have hpos : 0 < Nat.card {l // inc p l ∧ inc q l} := h.card_pair p q hpq ▸ h.pos
  obtain ⟨⟨l, hl⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨l, hl⟩

/-- Every block of a `2`-design has a point. -/
theorem IsTwoDesign.exists_inc (h : IsTwoDesign inc v k ℓ) (l : L) : ∃ p, inc p l := by
  have hpos : 0 < Nat.card {p // inc p l} := by
    rw [h.card_points_of_block l]
    have := h.two_le
    omega
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨p, hp⟩

/-- Every block of a `2`-design misses a point. -/
theorem IsTwoDesign.exists_not_inc (h : IsTwoDesign inc v k ℓ) (l : L) :
    ∃ p, ¬inc p l := by
  by_contra! hall
  have hk := h.card_points_of_block l
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), h.card_points] at hk
  exact h.lt_card.ne' hk

/-- In the incidence graph of a `2`-design, two distinct points are at distance `2`. -/
theorem IsTwoDesign.dist_incidenceGraph_inl_inl (h : IsTwoDesign inc v k ℓ) {p q : P}
    (hpq : p ≠ q) : (incidenceGraph inc).dist (.inl p) (.inl q) = 2 := by
  obtain ⟨l, hp, hq⟩ := h.exists_inc_inc p q
  have hw := (incidenceGraph_adj_inl_inr (inc := inc) p l).2 hp
  have hw' := (incidenceGraph_adj_inr_inl (inc := inc) l q).2 hq
  have hle := dist_le (.cons hw (.cons hw' .nil))
  have h0 : (incidenceGraph inc).dist (.inl p) (.inl q) ≠ 0 :=
    dist_ne_zero_iff_ne_and_reachable.2 ⟨by simpa using hpq, (hw.reachable.trans hw'.reachable)⟩
  have h1 : (incidenceGraph inc).dist (.inl p) (.inl q) ≠ 1 := by
    rw [Ne, dist_eq_one_iff_adj]
    exact incidenceGraph_not_adj_inl_inl p q
  simp only [Walk.length_cons, Walk.length_nil] at hle
  omega

/-- In the incidence graph of a `2`-design, a point and a block not through it are at
distance `3`. -/
theorem IsTwoDesign.dist_incidenceGraph_inl_inr (h : IsTwoDesign inc v k ℓ) {p : P} {l : L}
    (hpl : ¬inc p l) : (incidenceGraph inc).dist (.inl p) (.inr l) = 3 := by
  obtain ⟨q, hq⟩ := h.exists_inc l
  obtain ⟨m, hpm, hqm⟩ := h.exists_inc_inc p q
  have h1 := (incidenceGraph_adj_inl_inr (inc := inc) p m).2 hpm
  have h2 := (incidenceGraph_adj_inr_inl (inc := inc) m q).2 hqm
  have h3 := (incidenceGraph_adj_inl_inr (inc := inc) q l).2 hq
  have hle := dist_le (.cons h1 (.cons h2 (.cons h3 .nil)))
  simp only [Walk.length_cons, Walk.length_nil] at hle
  have h0 : (incidenceGraph inc).dist (.inl p) (.inr l) ≠ 0 :=
    dist_ne_zero_iff_ne_and_reachable.2
      ⟨Sum.inl_ne_inr, h1.reachable.trans (h2.reachable.trans h3.reachable)⟩
  have h1' : (incidenceGraph inc).dist (.inl p) (.inr l) ≠ 1 := by
    rw [Ne, dist_eq_one_iff_adj, incidenceGraph_adj_inl_inr]
    exact hpl
  -- a walk of length `2` from a point ends at a point
  have h2' : (incidenceGraph inc).dist (.inl p) (.inr l) ≠ 2 := by
    intro hd
    obtain ⟨w, hw⟩ := exists_walk_of_dist_ne_zero h0
    rw [hd] at hw
    match w, hw with
    | .cons (v := .inl _) ha _, _ => exact incidenceGraph_not_adj_inl_inl _ _ ha
    | .cons (v := .inr _) _ (.cons hb .nil), _ => exact incidenceGraph_not_adj_inr_inr _ _ hb
    | .cons (v := .inr _) _ .nil, hw => simp at hw
    | .cons (v := .inr _) _ (.cons _ (.cons _ _)), hw => simp at hw
  omega

/-- In the incidence graph of a symmetric design, two distinct blocks are at distance `2`. -/
theorem IsSymmetricDesign.dist_incidenceGraph_inr_inr (h : IsSymmetricDesign inc v k ℓ)
    {l m : L} (hlm : l ≠ m) : (incidenceGraph inc).dist (.inr l) (.inr m) = 2 := by
  have he := (incidenceGraphFlipIso inc).dist_eq (.inl l) (.inl m)
  rw [incidenceGraphFlipIso_inl, incidenceGraphFlipIso_inl] at he
  rw [he]
  exact h.flip.toIsTwoDesign.dist_incidenceGraph_inl_inl hlm

/-- The incidence graph of a `2`-design is connected. -/
theorem IsTwoDesign.connected_incidenceGraph (h : IsTwoDesign inc v k ℓ) :
    (incidenceGraph inc).Connected := by
  have hP : 0 < Nat.card P := by
    rw [h.card_points]
    have := h.two_le
    have := h.lt_card
    omega
  obtain ⟨p₀⟩ := (Nat.card_pos_iff.1 hP).1
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl p₀, ?_⟩
  rintro (q | l)
  · rcases eq_or_ne p₀ q with rfl | hpq
    · exact Reachable.refl _
    · exact Reachable.of_dist_ne_zero (by rw [h.dist_incidenceGraph_inl_inl hpq]; omega)
  · by_cases hpl : inc p₀ l
    · exact ((incidenceGraph_adj_inl_inr p₀ l).2 hpl).reachable
    · exact Reachable.of_dist_ne_zero (by rw [h.dist_incidenceGraph_inl_inr hpl]; omega)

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
