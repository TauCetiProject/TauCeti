/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Chordal.Basic
public import TauCeti.Combinatorics.SimpleGraph.Perfect.Comparability

import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Interval graphs

The *intersection graph* of a family of sets `I : V → Set α` (`SimpleGraph.intersectionGraph I`)
joins two distinct indices when their sets meet. When `α` is a linear order and every `I v` is
order-connected (`Set.OrdConnected`), for instance a closed, open or half-open interval of `ℝ`, or
empty, this is an *interval graph*. Interval graphs are chordal, and their complements are
comparability graphs, so the complements of interval graphs are perfect.

* Chordality: in an induced cycle `v₀ v₁ ⋯ vₙ₋₁` with `n ≥ 4`, pick points `p` of `I v₀ ∩ I v₁`,
  `q` of `I v₁ ∩ I v₂` and `t` of `I vₙ₋₁ ∩ I v₀`. As `I v₀` misses `q`, the point `q` does not
  lie between `p` and `t`, so either `t` lies between `p` and `q`, hence in `I v₁`, or `p` lies
  between `t` and `q`, hence in the order-connected union of `I v₂, …, I vₙ₋₁`, and then in
  `I vₙ₋₁`. Either way `I v₁` meets `I vₙ₋₁`, a chord.
* The complement: two disjoint order-connected sets lie one entirely below the other, so the
  indices of nonempty sets are strictly ordered by "every point of `I u` lies below every point of
  `I v`", whose comparable pairs are exactly the disjoint pairs. The indices of empty sets are put
  below all the others and well-ordered among themselves.

Order-connectedness cannot be dropped: the sets `{0, 1}`, `{1, 2}`, `{2, 3}`, `{3, 0}` of `ℕ`
have the 4-cycle as intersection graph (`SimpleGraph.not_isChordal_intersectionGraph_pair`).

## Main definitions

* `SimpleGraph.intersectionGraph I`: the intersection graph of a family of sets.

## Main results

* `SimpleGraph.isChordal_intersectionGraph`: interval graphs are chordal.
* `SimpleGraph.not_isChordal_intersectionGraph_pair`: without order-connectedness, the
  intersection graph need not be chordal.
* `SimpleGraph.isComparabilityGraph_compl_intersectionGraph`: the complement of an interval graph
  is a comparability graph.
* `SimpleGraph.isPerfect_compl_intersectionGraph`: the complement of an interval graph is perfect.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, Chapter 5,
  Exercise 44, for families of real intervals.
-/

public section

namespace SimpleGraph

variable {V α : Type*} {I : V → Set α}

/-- The *intersection graph* of a family of sets `I : V → Set α`: two distinct indices are adjacent
when their sets meet. -/
def intersectionGraph (I : V → Set α) : SimpleGraph V :=
  fromRel fun u v ↦ (I u ∩ I v).Nonempty

@[simp]
theorem intersectionGraph_adj {u v : V} :
    (intersectionGraph I).Adj u v ↔ u ≠ v ∧ (I u ∩ I v).Nonempty := by
  rw [intersectionGraph, fromRel_adj, Set.inter_comm (I v), or_self]

/-- Two distinct indices are adjacent in the complement of an intersection graph exactly when
their sets are disjoint. -/
theorem compl_intersectionGraph_adj {u v : V} :
    (intersectionGraph I)ᶜ.Adj u v ↔ u ≠ v ∧ Disjoint (I u) (I v) := by
  rw [compl_adj, intersectionGraph_adj, Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty]
  exact and_congr_right fun h ↦ by simp [h]

/-- **Interval graphs are chordal**: the intersection graph of a family of order-connected sets in
a linear order has no induced cycle on four or more vertices. -/
theorem isChordal_intersectionGraph [LinearOrder α] (hI : ∀ v, (I v).OrdConnected) :
    (intersectionGraph I).IsChordal := by
  rw [isChordal_def]
  rintro n hn ⟨f⟩
  -- `J i` is the set of the vertex at position `i` of the induced cycle `f`; for `i < j`, the
  -- sets `J i` and `J j` meet exactly when the positions are consecutive on the cycle.
  let J : ℕ → Set α := fun i ↦ if h : i < n then I (f ⟨i, h⟩) else ∅
  have hJ (i : ℕ) : (J i).OrdConnected := by
    by_cases h : i < n
    · simpa [J, h] using hI _
    · simpa [J, h] using Set.ordConnected_empty
  have hmeet {i j : ℕ} (hij : i < j) (hj : j < n) :
      (J i ∩ J j).Nonempty ↔ j = i + 1 ∨ (i = 0 ∧ j + 1 = n) := by
    have hadj := f.adj_cycleGraph_iff (by lia) (hij.trans hj) hj
    simp only [intersectionGraph_adj, ne_eq, f.injective.eq_iff, Fin.mk.injEq, hij.ne,
      not_false_eq_true, true_and] at hadj
    simp only [J, hij.trans hj, hj, ↓reduceDIte, hadj]
    lia
  have hnot : ¬(J 1 ∩ J (n - 1)).Nonempty := fun h ↦ by
    have := (hmeet (by lia) (by lia)).1 h
    lia
  obtain ⟨p, hp0, hp1⟩ := (hmeet (i := 0) (j := 1) (by lia) (by lia)).2 (by lia)
  obtain ⟨q, hq1, hq2⟩ := (hmeet (i := 1) (j := 2) (by lia) (by lia)).2 (by lia)
  obtain ⟨t, ht0, htn⟩ := (hmeet (i := 0) (j := n - 1) (by lia) (by lia)).2 (by lia)
  -- `q` does not lie between `p` and `t`, since `J 0` contains these and misses `q`
  have hq : q ∉ Set.uIcc p t := fun h ↦ by
    have := (hmeet (i := 0) (j := 2) (by lia) (by lia)).1 ⟨q, (hJ 0).uIcc_subset hp0 ht0 h, hq2⟩
    lia
  -- the union of `J 2, …, J (n - 1)` is order-connected, and contains `q` and `t`
  have hU : (⋃ i ≤ n - 3, J (i + 2)).OrdConnected :=
    Set.ordConnected_biUnion_le (fun _ _ ↦ hJ _) fun i hi ↦ (hmeet (by lia) (by lia)).2 (by lia)
  have htU : t ∈ ⋃ i ≤ n - 3, J (i + 2) :=
    Set.mem_iUnion₂.2 ⟨n - 3, le_rfl, by rwa [show n - 3 + 2 = n - 1 by lia]⟩
  have hqU : q ∈ ⋃ i ≤ n - 3, J (i + 2) := Set.mem_iUnion₂.2 ⟨0, by lia, hq2⟩
  -- so either `t` lies between `p` and `q`, or `p` lies between `t` and `q`
  have key : t ∈ Set.uIcc p q ∨ p ∈ Set.uIcc t q := by
    simp only [Set.mem_uIcc] at hq ⊢
    grind
  rcases key with h | h
  · -- then `t` lies in `J 1`
    exact hnot ⟨t, (hJ 1).uIcc_subset hp1 hq1 h, htn⟩
  · -- then `p` lies in some `J (i + 2)`, which meets `J 0` only for `i + 2 = n - 1`
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.1 (hU.uIcc_subset htU hqU h)
    have := (hmeet (i := 0) (j := i + 2) (by lia) (by lia)).1 ⟨p, hp0, hpi⟩
    obtain rfl : i = n - 3 := by lia
    exact hnot ⟨p, hp1, by rwa [show n - 3 + 2 = n - 1 by lia] at hpi⟩

/-- Order-connectedness cannot be dropped from `SimpleGraph.isChordal_intersectionGraph`: the sets
`{0, 1}`, `{1, 2}`, `{2, 3}`, `{3, 0}` of `ℕ` have the 4-cycle as intersection graph. -/
theorem not_isChordal_intersectionGraph_pair :
    ¬(intersectionGraph fun i : Fin 4 ↦ ({(i : ℕ), ((i + 1 : Fin 4) : ℕ)} : Set ℕ)).IsChordal := by
  have : (intersectionGraph fun i : Fin 4 ↦ ({(i : ℕ), ((i + 1 : Fin 4) : ℕ)} : Set ℕ)) =
      cycleGraph 4 := by
    ext i j
    rw [intersectionGraph_adj, ← Finset.coe_pair, ← Finset.coe_pair, ← Finset.coe_inter,
      Finset.coe_nonempty]
    revert i j
    decide
  exact this ▸ not_isChordal_cycleGraph le_rfl

/-- **The complement of an interval graph is a comparability graph**: for a family of
order-connected sets in a linear order, two indices are adjacent in the complement of the
intersection graph exactly when they are comparable in a strict order on the indices. -/
theorem isComparabilityGraph_compl_intersectionGraph [LinearOrder α]
    (hI : ∀ v, (I v).OrdConnected) : (intersectionGraph I)ᶜ.IsComparabilityGraph := by
  -- the indices of empty sets come first, well-ordered among themselves; the others are ordered by
  -- the position of their sets
  let r : V → V → Prop := fun u v ↦ (I u = ∅ ∧ I v = ∅ ∧ WellOrderingRel u v) ∨
    ((I v).Nonempty ∧ ∀ x ∈ I u, ∀ y ∈ I v, x < y)
  have : IsStrictOrder V r :=
    { irrefl u := by
        rintro (⟨-, -, h⟩ | ⟨⟨x, hx⟩, h⟩)
        · exact irrefl u h
        · exact lt_irrefl x (h x hx x hx)
      trans u v w := by
        rintro (⟨hu, -, huv⟩ | ⟨⟨y, hy⟩, huv⟩) (⟨hv', hw, hvw⟩ | ⟨hw, hvw⟩)
        · exact Or.inl ⟨hu, hw, _root_.trans huv hvw⟩
        · exact Or.inr ⟨hw, by simp [hu]⟩
        · simp [hv'] at hy
        · exact Or.inr ⟨hw, fun x hx z hz ↦ (huv x hx y hy).trans (hvw y hy z hz)⟩ }
  have hdisj {u v : V} (h : r u v) : Disjoint (I u) (I v) := by
    rcases h with ⟨hu, -, -⟩ | ⟨-, h⟩
    · simp [hu]
    · exact Set.disjoint_left.2 fun x hxu hxv ↦ lt_irrefl x (h x hxu x hxv)
  refine isComparabilityGraph_def.2 ⟨r, this, ?_⟩
  ext u v
  rw [compl_intersectionGraph_adj, fromRel_adj]
  refine and_congr_right fun huv ↦ ⟨fun h ↦ ?_, fun h ↦ h.elim hdisj fun h ↦ (hdisj h).symm⟩
  rcases (I u).eq_empty_or_nonempty with hu | hu <;>
    rcases (I v).eq_empty_or_nonempty with hv | hv
  · rcases trichotomous_of WellOrderingRel u v with h | h | h
    · exact Or.inl (Or.inl ⟨hu, hv, h⟩)
    · exact absurd h huv
    · exact Or.inr (Or.inl ⟨hv, hu, h⟩)
  · exact Or.inl (Or.inr ⟨hv, by simp [hu]⟩)
  · exact Or.inr (Or.inr ⟨hu, by simp [hv]⟩)
  · rcases (hI u).forall_lt_or_forall_gt_of_disjoint (hI v) h with h | h
    · exact Or.inl (Or.inr ⟨hv, h⟩)
    · exact Or.inr (Or.inr ⟨hu, fun x hx y hy ↦ h y hy x hx⟩)

/-- **The complement of an interval graph is perfect.** -/
theorem isPerfect_compl_intersectionGraph [LinearOrder α] (hI : ∀ v, (I v).OrdConnected) :
    (intersectionGraph I)ᶜ.IsPerfect :=
  (isComparabilityGraph_compl_intersectionGraph hI).isPerfect

end SimpleGraph
