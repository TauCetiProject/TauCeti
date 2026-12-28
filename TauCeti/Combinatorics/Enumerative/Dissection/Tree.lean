/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Dissection.SDissection
public import TauCeti.Combinatorics.Tree.Plane.STree.Basic
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Group.List.ConsecutivePairs
import TauCeti.Data.Finset.Sort
import TauCeti.Data.List.Chain
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The plane tree of a dissection of a convex polygon

A dissection of a convex polygon is recorded by a plane tree. The internal vertices of the tree are
the regions of the dissection and its leaves are the sides of the polygon other than the root side,
from left to right. The root is the region at the root side `(0, N - 1)`. The children of a region
correspond to its other sides, read from left to right: behind a side of the region there is either
the next region, when the side is a diagonal of the dissection, or nothing, when it is a side of the
polygon, and then the child is a leaf. A further copy of a chord, drawn beside it, bounds a region
with two sides and gives a vertex with one child.

For a set `S` of natural numbers, this is a bijection from the `S`-dissections of the `(m + 1)`-gon
with `r` regions onto the plane `S`-trees with `m` leaves and `r` internal vertices: a region with
`k + 1` sides becomes a vertex with `k` children.

## Main definitions

* `TauCeti.Polygon.dissectionTree D μ c`: the plane tree of the part of the dissection `(D, μ)`
  below the chord `c`. For the root side `c` this is the tree of the whole dissection.

## Main results

* `TauCeti.Polygon.leafCount_dissectionTree`: the tree below the chord `(a, b)` has `b - a` leaves.
* `TauCeti.Polygon.bijOn_dissectionTree`: the tree of a dissection is a bijection from the
  `S`-dissections of the `(m + 1)`-gon with `r` regions onto the plane `S`-trees with `m + r`
  vertices, of which `m` are leaves.
* `TauCeti.Polygon.card_sDissections`: these two sets have the same cardinality.

## Implementation notes

An internal vertex of a plane tree spans the chord `(i, j)` if the leaves above it in the tree are
those with the numbers `i, …, j - 1`. The proof compares sums over the internal vertices of the
tree, of a function of the spanned chord and the number of children, with sums over the regions
below a chord. This one comparison gives the number of regions, the numbers of their sides, and the
multiset of the spanned chords. The bijection follows, because a plane tree is determined by the
number of its leaves and the multiset of the chords that its internal vertices span.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press (2023),
  Proposition 6.2.1 (vi), p. 184.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  §I.5.3, pp. 73–74, for triangulations.
-/

public section

open Finset TauCeti.PlaneTree

namespace TauCeti

/-! ### Sums over the internal vertices of a plane tree -/

section TreeSum

variable {A : Type*} [AddCommMonoid A]

mutual
/-- Let the leaves of `t` be numbered `a, a + 1, …` from left to right. This is the sum over the
internal vertices of `t` of `φ i j k`, where the leaves of the subtree of the vertex are those from
`i` to `j - 1` and `k` is its number of children. -/
private def treeSum (φ : ℕ → ℕ → ℕ → A) (a : ℕ) : PlaneTree Unit → A
  | .node _ ts => (if ts = [] then 0 else φ a (a + (ts.map leafCount).sum) ts.length) +
      forestSum φ a ts
/-- The sum of `treeSum` over the trees of a forest whose leaves are numbered `a, a + 1, …` from
left to right. -/
private def forestSum (φ : ℕ → ℕ → ℕ → A) (a : ℕ) : PlaneForest Unit → A
  | [] => 0
  | t :: f => treeSum φ a t + forestSum φ (a + t.leafCount) f
end

variable (φ : ℕ → ℕ → ℕ → A) (a : ℕ)

private theorem forestSum_nil : forestSum φ a [] = 0 := by rw [forestSum]
private theorem forestSum_cons (t : PlaneTree Unit) (f : PlaneForest Unit) :
    forestSum φ a (t :: f) = treeSum φ a t + forestSum φ (a + t.leafCount) f := by rw [forestSum]
private theorem treeSum_leaf (u : Unit) : treeSum φ a (leaf u) = 0 := by
  rw [leaf_def, treeSum, forestSum]; simp
private theorem treeSum_node {ts : PlaneForest Unit} (h : ts ≠ []) : treeSum φ a (node () ts) =
    φ a (a + (node () ts).leafCount) ts.length + forestSum φ a ts := by
  rw [treeSum, ite_eq_right h, leafCount_node_of_ne_nil _ h]

private theorem treeSum_iterate (t : PlaneTree Unit) (n : ℕ) :
    treeSum φ a ((fun t ↦ node () [t])^[n] t) =
      n • φ a (a + t.leafCount) 1 + treeSum φ a t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', treeSum_node _ _ (by simp), forestSum_cons, forestSum_nil, ih,
      leafCount_node_of_ne_nil _ (by simp)]
    simp [succ_nsmul', add_assoc]
end TreeSum

/-- Summing `1` counts the internal vertices. -/
private theorem treeSum_one (t : PlaneTree Unit) (a : ℕ) :
    treeSum (fun _ _ _ ↦ 1) a t = t.degrees.countP (· ≠ 0) := by
  induction t generalizing a with
  | step u ts ih =>
    have hf : ∀ (f : PlaneForest Unit) (a : ℕ), (∀ t ∈ f, t ∈ ts) →
        forestSum (fun _ _ _ ↦ 1) a f = (PlaneForest.degrees f).countP (· ≠ 0) := by
      intro f
      induction f with
      | nil => simp [forestSum_nil]
      | cons t f ihf =>
        intro a h
        rw [forestSum_cons, ih t (h t (by simp)), ihf _ fun s hs ↦ h s (by simp [hs])]
        simp
    rw [treeSum, hf ts a fun _ ↦ id]
    by_cases h : ts = [] <;> simp [h, add_comm]

/-- A tree is an `S`-tree if and only if no internal vertex has its number of children outside
`S`. -/
private theorem treeSum_eq_zero_iff (S : Set ℕ) [DecidablePred (· ∈ S)] (t : PlaneTree Unit)
    (a : ℕ) :
    treeSum (fun _ _ k ↦ if k ∈ S then 0 else 1) a t = 0 ↔ t.IsSTree S := by
  induction t generalizing a with
  | step u ts ih =>
    have hf : ∀ (f : PlaneForest Unit) (a : ℕ), (∀ t ∈ f, t ∈ ts) →
        (forestSum (fun _ _ k ↦ if k ∈ S then 0 else 1) a f = 0 ↔ ∀ t ∈ f, t.IsSTree S) := by
      intro f
      induction f with
      | nil => simp [forestSum_nil]
      | cons t f ihf =>
        intro a h
        rw [forestSum_cons, Nat.add_eq_zero_iff, ih t (h t (by simp)),
          ihf _ fun s hs ↦ h s (by simp [hs])]
        simp
    rw [treeSum, Nat.add_eq_zero_iff, hf ts a fun _ ↦ id, isSTree_node_iff]
    by_cases h : ts = [] <;> simp [h]

/-- The chords spanned by the internal vertices of a tree whose leaves are numbered `a, a + 1, …`,
with multiplicities. -/
private abbrev spans (a : ℕ) (t : PlaneTree Unit) : Multiset (ℕ × ℕ) :=
  treeSum (fun x y _ ↦ {(x, y)}) a t

/-- The chords spanned by the internal vertices of a forest whose leaves are numbered
`a, a + 1, …`, with multiplicities. -/
private abbrev forestSpans (a : ℕ) (f : PlaneForest Unit) : Multiset (ℕ × ℕ) :=
  forestSum (fun x y _ ↦ {(x, y)}) a f

/-- The members of `M` are pairwise noncrossing chords of the polygon with vertices `a, …, b`. -/
private def IsNoncrossing (a b : ℕ) (M : Multiset (ℕ × ℕ)) : Prop :=
  (∀ x ∈ M, a ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ b) ∧
    ∀ x ∈ M, ∀ y ∈ M, ¬(x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2)

/-- The chords spanned in a forest are noncrossing if those spanned in its trees are. -/
private theorem isNoncrossing_forestSpans_of_forall (f : PlaneForest Unit)
    (ih : ∀ t ∈ f, ∀ a, IsNoncrossing a (a + t.leafCount) (spans a t)) (a : ℕ) :
    IsNoncrossing a (a + (f.map leafCount).sum) (forestSpans a f) := by
  induction f generalizing a with
  | nil => simp [forestSum_nil, IsNoncrossing]
  | cons t f ihf =>
    have h₁ := ih t (by simp) a
    have h₂ := ihf (fun s hs ↦ ih s (by simp [hs])) (a + t.leafCount)
    rw [forestSpans, forestSum_cons]
    simp only [IsNoncrossing, Multiset.mem_add, List.map_cons, List.sum_cons] at h₁ h₂ ⊢
    grind

/-- The chords spanned in a tree are noncrossing. -/
private theorem isNoncrossing_spans (t : PlaneTree Unit) (a : ℕ) :
    IsNoncrossing a (a + t.leafCount) (spans a t) := by
  induction t generalizing a with
  | step u ts ih =>
    have h := isNoncrossing_forestSpans_of_forall ts ih a
    by_cases hts : ts = []
    · subst hts
      simp [spans, ← leaf_def, treeSum_leaf, IsNoncrossing]
    · have hpos := (node u ts).leafCount_pos
      rw [spans, treeSum_node _ _ hts]
      rw [leafCount_node_of_ne_nil _ hts] at hpos ⊢
      simp only [IsNoncrossing, Multiset.mem_add, Multiset.mem_singleton] at h ⊢
      grind

/-- The chords spanned in a forest are noncrossing. -/
private theorem isNoncrossing_forestSpans (f : PlaneForest Unit) (a : ℕ) :
    IsNoncrossing a (a + (f.map leafCount).sum) (forestSpans a f) :=
  isNoncrossing_forestSpans_of_forall f (fun t _ ↦ isNoncrossing_spans t) a

/-- If two nonempty forests span the same chords, then the first tree of one does not have fewer
leaves than the first tree of the other. -/
private theorem not_leafCount_lt {s t : PlaneTree Unit} {f g : PlaneForest Unit} {a : ℕ}
    (h : forestSpans a (s :: f) = forestSpans a (t :: g)) : ¬s.leafCount < t.leafCount := by
  intro hlt
  obtain ⟨u, ts⟩ := t
  have hpos := s.leafCount_pos
  have hts : ts ≠ [] := by
    rintro rfl
    rw [← leaf_def, leafCount_leaf] at hlt
    omega
  have hmem : (a, a + (node u ts).leafCount) ∈ forestSpans a (s :: f) := by
    rw [h, forestSpans, forestSum_cons, treeSum_node _ _ hts]
    simp
  rw [forestSpans, forestSum_cons, Multiset.mem_add] at hmem
  rcases hmem with hmem | hmem
  · have := (isNoncrossing_spans s a).1 _ hmem
    simp only at this
    omega
  · have := (isNoncrossing_forestSpans f _).1 _ hmem
    simp only at this
    omega

/-- The chords spanned in the first tree of a forest are those that end at or before its last
leaf. -/
private theorem filter_forestSpans_cons (t : PlaneTree Unit) (f : PlaneForest Unit) (a : ℕ) :
    (forestSpans a (t :: f)).filter (fun x ↦ x.2 ≤ a + t.leafCount) = spans a t := by
  rw [forestSpans, forestSum_cons, Multiset.filter_add, Multiset.filter_eq_self.2
    fun x hx ↦ ((isNoncrossing_spans t a).1 x hx).2.2, Multiset.filter_eq_nil.2, add_zero]
  intro x hx
  have := (isNoncrossing_forestSpans f _).1 x hx
  omega

/-- A plane forest is determined by its number of leaves and the chords spanned by its internal
vertices. -/
private theorem eq_of_forestSpans_eq (f : PlaneForest Unit) : ∀ (g : PlaneForest Unit) (a : ℕ),
    (f.map leafCount).sum = (g.map leafCount).sum → forestSpans a f = forestSpans a g → f = g := by
  induction hn : PlaneForest.size f using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  intro g a hL h
  match f, g with
  | [], [] => rfl
  | [], t :: g => have := t.leafCount_pos; simp at hL; omega
  | t :: f, [] => have := t.leafCount_pos; simp at hL; omega
  | s :: f, t :: g =>
    have hst : s.leafCount = t.leafCount :=
      le_antisymm (not_lt.1 (not_leafCount_lt h.symm)) (not_lt.1 (not_leafCount_lt h))
    have h₁ : spans a s = spans a t := by
      rw [← filter_forestSpans_cons s f, ← filter_forestSpans_cons t g, h, hst]
    have h₂ : forestSpans (a + s.leafCount) f = forestSpans (a + s.leafCount) g := by
      rw [forestSpans, forestSpans, forestSum_cons, forestSum_cons] at h
      rw [spans, spans] at h₁
      rw [h₁, ← hst] at h
      exact add_left_cancel h
    have hsize := s.size_pos
    rw [PlaneForest.size_cons] at hn
    obtain rfl : f = g := ih (PlaneForest.size f) (by omega) f rfl g _ (by simpa [hst] using hL) h₂
    congr 1
    obtain ⟨u, ts⟩ := s
    obtain ⟨v, us⟩ := t
    by_cases hts : ts = [] <;> by_cases hus : us = []
    · rw [hts, hus]
    · rw [hts, ← leaf_def, spans, spans, treeSum_leaf, treeSum_node _ _ hus] at h₁
      exact absurd (congrArg Multiset.card h₁) (by simp)
    · rw [hus, ← leaf_def, spans, spans, treeSum_leaf, treeSum_node _ _ hts] at h₁
      exact absurd (congrArg Multiset.card h₁) (by simp)
    · rw [spans, spans, treeSum_node _ _ hts, treeSum_node _ _ hus, hst] at h₁
      rw [leafCount_node_of_ne_nil _ hts, leafCount_node_of_ne_nil _ hus] at hst
      rw [ih (PlaneForest.size ts) (by rw [size_node] at hn; rw [PlaneForest.size_def]; omega) ts
        rfl us a hst (add_left_cancel h₁)]

namespace Polygon

/-! ### The tree of a dissection -/

variable {S : Set ℕ} {N : ℕ} {D : Finset (Fin N × Fin N)} {μ : Fin N × Fin N →₀ ℕ}
  {c p e : Fin N × Fin N}

/-- The plane tree of the part of a dissection `D`, with `μ d` further copies of each chord `d`,
below the chord `c`. It starts with a chain of `μ c` vertices with one child each, one for each
further copy of `c`. If `c` is a side of the polygon, the chain ends in a leaf. Otherwise it ends in
the vertex of the region below `c`, whose children are the trees below the chords `(v, v')` for the
consecutive vertices `v < v'` of this region, from left to right.

In a dissection consecutive vertices of the region below `c` are nearer to each other than the
endpoints of `c`. The comparison in the definition makes the recursion terminate for every `D`; see
`TauCeti.Polygon.dissectionTree_of_two_le` for the equation without it. -/
def dissectionTree (D : Finset (Fin N × Fin N)) (μ : Fin N × Fin N →₀ ℕ) (c : Fin N × Fin N) :
    PlaneTree Unit :=
  (fun t ↦ .node () [t])^[μ c] <|
    if IsSide N c then .leaf () else
      .node () <| ((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map fun p ↦
        if p.2.val - p.1.val < c.2.val - c.1.val then dissectionTree D μ p else .leaf ()
termination_by c.2.val - c.1.val

/-- The tree below a side is a chain of one vertex for each further copy of the side, ending in a
leaf. -/
theorem dissectionTree_of_isSide (hc : IsSide N c) :
    dissectionTree D μ c = (fun t ↦ .node () [t])^[μ c] (.leaf ()) := by
  rw [dissectionTree, ite_eq_left hc]

/-- Consecutive vertices of the region below `c` lie in `c`, and they are nearer to each other than
the endpoints of `c`. -/
private theorem of_mem_consecutivePairs_regionVertices (hD : IsDissection N D)
    (hc : c.1.val + 2 ≤ c.2.val)
    (hp : p ∈ ((regionVertices D c).sort (· ≤ ·)).consecutivePairs) :
    c.1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ c.2 ∧ p.2.val - p.1.val < c.2.val - c.1.val := by
  have h₁ := (mem_regionVertices.1 ((mem_sort _).1 (List.of_mem_zip hp).1)).1
  have h₂ := (mem_regionVertices.1 ((mem_sort _).1
    (List.mem_of_mem_tail (List.of_mem_zip hp).2))).1
  have hlt : p.1 < p.2 := isChain_sort_regionVertices.rel_of_mem_consecutivePairs hp
  obtain ⟨k, hk, hk₁, hk₂, -⟩ := exists_mem_regionVertices_left (isDissection_iff.1 hD).2 hc
  have := isChain_sort_regionVertices.not_lt_and_lt_of_mem_consecutivePairs hp ((mem_sort _).2 hk)
  refine ⟨h₁.1, hlt, h₂.2, ?_⟩
  simp only [Fin.lt_def, Fin.le_def] at *
  omega

/-- The tree below a chord `c` that is not a side is a chain of one vertex for each further copy of
`c`, ending in a vertex whose children are the trees below the chords between consecutive vertices
of the region below `c`. -/
theorem dissectionTree_of_two_le (hD : IsDissection N D) (hc : c.1.val + 2 ≤ c.2.val) :
    dissectionTree D μ c = (fun t ↦ .node () [t])^[μ c] (.node () <|
      ((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map (dissectionTree D μ)) := by
  rw [dissectionTree, ite_eq_right (by rw [isSide_iff]; omega)]
  congr 2
  exact List.map_congr_left fun p hp ↦
    ite_eq_left (of_mem_consecutivePairs_regionVertices hD hc hp).2.2.2

private theorem consecutivePairs_regionVertices_ne_nil (hc : c.1 < c.2) :
    ((regionVertices D c).sort (· ≤ ·)).consecutivePairs ≠ [] := by
  have h : 1 < #(regionVertices D c) := one_lt_card.2
    ⟨_, left_mem_regionVertices hc.le, _, right_mem_regionVertices hc.le, hc.ne⟩
  rw [← List.length_pos_iff]
  simp
  omega

/-- The leaves of the tree below the chord `(a, b)` are the `b - a` sides of the polygon below
it. -/
theorem leafCount_dissectionTree (hD : IsDissection N D) (hc : c.1 < c.2) :
    (dissectionTree D μ c).leafCount = c.2.val - c.1.val := by
  induction hn : c.2.val - c.1.val using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases hs : IsSide N c
  · rw [dissectionTree_of_isSide hs, leafCount_iterate_node_singleton, leafCount_leaf]
    rw [isSide_iff] at hs
    omega
  · have hc2 : c.1.val + 2 ≤ c.2.val := by
      rw [isSide_iff] at hs; rw [Fin.lt_def] at hc; omega
    rw [dissectionTree_of_two_le hD hc2, leafCount_iterate_node_singleton,
      leafCount_node_of_ne_nil _ (by simpa using consecutivePairs_regionVertices_ne_nil hc),
      List.map_map, ← hn]
    have htel := List.sum_consecutivePairs_sub_eq_sub (fun v : Fin N ↦ (v.val : ℤ))
      (head?_sort_regionVertices (D := D) hc.le) (getLast?_sort_regionVertices hc.le)
    zify [show c.1.val ≤ c.2.val from hc.le]
    rw [← htel, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hp' := of_mem_consecutivePairs_regionVertices hD hc2 hp
    simp only [Function.comp_apply]
    rw [ih _ (hn ▸ hp'.2.2.2) hp'.2.1 rfl, Nat.cast_sub (show p.1.val ≤ p.2.val from hp'.2.1.le)]

/-! ### Sums over the internal vertices are sums over the regions -/

/-- If the tree `T (v, v')` has `v' - v` leaves for the consecutive members `v, v'` of a list of
vertices, then a sum over the internal vertices of the forest of these trees is the sum of the sums
over the trees, with the leaves of `T (v, v')` numbered from `v`. -/
private theorem forestSum_consecutivePairs {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)
    (T : Fin N × Fin N → PlaneTree Unit) {l : List (Fin N)} {a : Fin N} (ha : l.head? = some a)
    (hT : ∀ p ∈ l.consecutivePairs, p.1.val + (T p).leafCount = p.2.val) :
    forestSum φ a (l.consecutivePairs.map T) =
      (l.consecutivePairs.map fun p ↦ treeSum φ p.1 (T p)).sum := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    obtain rfl : x = a := by simpa using ha
    cases l with
    | nil => simp [List.consecutivePairs, forestSum_nil]
    | cons b l =>
      rw [List.consecutivePairs_cons_cons] at hT ⊢
      simp only [List.mem_cons, forall_eq_or_imp] at hT
      rw [List.map_cons, forestSum_cons, hT.1, ih (by simp) hT.2, List.map_cons, List.sum_cons]

/-- The contribution of a chord `e` to a sum over the regions: `φ i j 1` for each further copy of
`e = (i, j)`, and, if `P` holds, `φ i j k` for the region below `e`, which has `k + 1` sides. -/
private def weight {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)
    (D : Finset (Fin N × Fin N)) (μ : Fin N × Fin N →₀ ℕ) (e : Fin N × Fin N) (P : Prop)
    [Decidable P] : A :=
  μ e • φ e.1 e.2 1 + if P then φ e.1 e.2 (#(regionVertices D e) - 1) else 0

section Key

variable {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)

/-- A chord below `c`, other than `c`, that contributes to the sum is a diagonal of `D` or a
side. -/
private theorem mem_or_isSide_of_weight_ne_zero
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (he : e ≠ c)
    (h₁ : c.1 ≤ e.1) (h₂ : e.2 ≤ c.2) (hw : weight φ D μ e (e ∈ D) ≠ 0) : e ∈ D ∨ IsSide N e := by
  by_contra! h
  refine hw ?_
  have h0 : e ∉ μ.support := fun h' ↦ by
    have hr := isRootSide_iff.1 (((hμ e h').resolve_left h.1).resolve_left h.2)
    have := c.2.isLt
    rw [Fin.le_def] at h₁ h₂
    exact he (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  simp [weight, h.1, Finsupp.notMem_support_iff.1 h0]

/-- The endpoints of a diagonal of `D` or a side are in increasing order. -/
private theorem fst_lt_snd (hD : IsDissection N D) (he : e ∈ D ∨ IsSide N e) : e.1 < e.2 := by
  rw [Fin.lt_def]
  rcases he with he | he
  · have := ((isDiagonal_iff e).1 (hD.isDiagonal he)).1
    omega
  · have := isSide_iff.1 he
    omega

/-- Every chord that contributes and lies below `c`, other than `c`, lies below exactly one of the
chords between consecutive vertices of the region below `c`. -/
private theorem sum_consecutivePairs_weight (hD : IsDissection N D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (hc : c.1.val + 2 ≤ c.2.val)
    (e : Fin N × Fin N) :
    (((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map fun p ↦
      if p.1 ≤ e.1 ∧ e.2 ≤ p.2 then weight φ D μ e (e ∈ D) else 0).sum =
      if e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2 then weight φ D μ e (e ∈ D) else 0 := by
  have hc' : c.1 ≤ c.2 := Fin.le_def.2 (by omega)
  by_cases hw : weight φ D μ e (e ∈ D) = 0
  · simp [hw]
  by_cases he : e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2
  · have heD := mem_or_isSide_of_weight_ne_zero φ hμ he.1 he.2.1 he.2.2 hw
    rw [ite_eq_left he]
    refine isChain_sort_regionVertices.sum_consecutivePairs_ite (fst_lt_snd hD heD)
      ⟨_, (mem_sort _).2 (left_mem_regionVertices hc'), he.2.1⟩
      ⟨_, (mem_sort _).2 (right_mem_regionVertices hc'), he.2.2⟩ (fun v hv hlt ↦ ?_) _
    rcases heD with heD | heD
    · exact (mem_regionVertices.1 ((mem_sort _).1 hv)).2 e heD he.1 he.2.1 he.2.2 hlt
    · simp only [isSide_iff, Fin.lt_def] at heD hlt
      omega
  · rw [ite_eq_right he]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have hp' := of_mem_consecutivePairs_regionVertices hD hc hp
    refine ite_eq_right fun h ↦ he ⟨?_, hp'.1.trans h.1, h.2.trans hp'.2.2.1⟩
    rintro rfl
    simp only [Fin.le_def] at h
    omega

/-- The sum over the internal vertices of the tree below a side. -/
private theorem treeSum_dissectionTree_of_isSide (hD : IsDissection N D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (hc : IsSide N c) :
    treeSum φ c.1 (dissectionTree D μ c) =
      ∑ e, if c.1 ≤ e.1 ∧ e.2 ≤ c.2 then
        weight φ D μ e (e ∈ D ∨ e = c ∧ ¬IsSide N c) else 0 := by
  rw [dissectionTree_of_isSide hc, treeSum_iterate, leafCount_leaf, treeSum_leaf, add_zero,
    sum_eq_single c _ (by simp)]
  · have : c ∉ D := fun h ↦ hc.not_isDiagonal (hD.isDiagonal h)
    simp [weight, this, hc, isSide_iff.1 hc]
  · intro e _ he
    refine ite_eq_right_iff.2 fun hin ↦ ?_
    simp only [he, false_and, or_false]
    by_contra hw
    have := fst_lt_snd hD (mem_or_isSide_of_weight_ne_zero φ hμ he hin.1 hin.2 hw)
    rw [isSide_iff] at hc
    simp only [Fin.lt_def, Fin.le_def] at this hin
    exact he (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- The sum over the regions below a chord `c` that is not a side splits into the contribution of
`c` and the contributions of the other chords below `c`. -/
private theorem ite_weight_eq_add (hs : ¬IsSide N c) (e : Fin N × Fin N) :
    (if c.1 ≤ e.1 ∧ e.2 ≤ c.2 then
      weight φ D μ e (e ∈ D ∨ e = c ∧ ¬IsSide N c) else 0) =
      (if e = c then μ c • φ c.1 c.2 1 + φ c.1 c.2 (#(regionVertices D c) - 1) else 0) +
        if e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2 then weight φ D μ e (e ∈ D) else 0 := by
  by_cases he : e = c
  · subst he
    simp [weight, hs]
  · simp [he]

/-- **Regions and internal vertices.** A sum over the internal vertices of the tree below `c`, whose
leaves are numbered by the left endpoints of the sides below `c`, is the sum over the regions
below `c`. -/
private theorem treeSum_dissectionTree (hD : IsDissection N D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (hc : c.1 < c.2) :
    treeSum φ c.1 (dissectionTree D μ c) =
      ∑ e, if c.1 ≤ e.1 ∧ e.2 ≤ c.2 then
        weight φ D μ e (e ∈ D ∨ e = c ∧ ¬IsSide N c) else 0 := by
  induction hn : c.2.val - c.1.val using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases hs : IsSide N c
  · exact treeSum_dissectionTree_of_isSide φ hD hμ hs
  have hc2 : c.1.val + 2 ≤ c.2.val := by
    rw [isSide_iff] at hs
    rw [Fin.lt_def] at hc
    omega
  have hleaf := leafCount_dissectionTree (μ := μ) hD hc
  rw [dissectionTree_of_two_le hD hc2, leafCount_iterate_node_singleton] at hleaf
  -- the trees below the chords between consecutive vertices of the region
  have hpair : ∀ p ∈ ((regionVertices D c).sort (· ≤ ·)).consecutivePairs,
      treeSum φ p.1 (dissectionTree D μ p) =
        ∑ e, if p.1 ≤ e.1 ∧ e.2 ≤ p.2 then weight φ D μ e (e ∈ D) else 0 := by
    intro p hp
    have hp' := of_mem_consecutivePairs_regionVertices hD hc2 hp
    rw [ih _ (hn ▸ hp'.2.2.2) hp'.2.1 rfl]
    refine sum_congr rfl fun e _ ↦ ?_
    have : e = p ∧ ¬IsSide N p → e ∈ D := fun h ↦ h.1 ▸
      (eq_or_mem_of_mem_consecutivePairs_regionVertices (isDissection_iff.1 hD).2 hp).resolve_left
        fun h' ↦ h.2 (isSide_iff.2 h')
    simp only [weight, or_iff_left_of_imp this]
  have hswap := Multiset.sum_map_sum
    (m := (((regionVertices D c).sort (· ≤ ·)).consecutivePairs : Multiset (Fin N × Fin N)))
    (s := (univ : Finset (Fin N × Fin N)))
    (f := fun p e ↦ if p.1 ≤ e.1 ∧ e.2 ≤ p.2 then weight φ D μ e (e ∈ D) else 0)
  simp only [Multiset.map_coe, Multiset.sum_coe, sum_consecutivePairs_weight φ hD hμ hc2] at hswap
  rw [dissectionTree_of_two_le hD hc2, treeSum_iterate, treeSum_node _ _
    (by simpa using consecutivePairs_regionVertices_ne_nil hc), hleaf,
    forestSum_consecutivePairs φ _ (head?_sort_regionVertices hc.le) fun p hp ↦ ?_,
    List.map_congr_left hpair, hswap, sum_congr rfl fun e _ ↦ ite_weight_eq_add φ hs e,
    sum_add_distrib, sum_ite_eq' univ c, ite_eq_left (mem_univ c), add_assoc,
    show c.1.val + (c.2.val - c.1.val) = c.2.val by omega]
  · simp
  · have hp' := (of_mem_consecutivePairs_regionVertices hD hc2 hp).2.1
    rw [leafCount_dissectionTree hD hp']
    rw [Fin.lt_def] at hp'
    omega

end Key

/-! ### The tree of the whole dissection -/

section Root

variable {m : ℕ} {D D' : Finset (Fin (m + 1) × Fin (m + 1))}
  {μ μ' : Fin (m + 1) × Fin (m + 1) →₀ ℕ}

/-- A sum over the internal vertices of the tree of a dissection is the sum over the regions, one
below the root side, one below each diagonal, and one for each further copy of a chord. -/
private theorem treeSum_dissectionTree_root {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)
    (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) :
    treeSum φ 0 (dissectionTree D μ (0, Fin.last m)) =
      ∑ e, weight φ D μ e (e ∈ D ∨ IsRootSide (m + 1) e) := by
  have h := treeSum_dissectionTree (c := (0, Fin.last m)) φ hD
    hμ (Fin.lt_def.2 (by simp; omega))
  rw [Fin.val_zero] at h
  rw [h]
  have hs : ¬IsSide (m + 1) (0, Fin.last m) := by simp [isSide_iff]; omega
  exact sum_congr rfl fun e _ ↦ by simp [weight, hs, Fin.le_last]

/-- The number of internal vertices of the tree of a dissection that span the chord `e`. -/
private theorem count_spans_dissectionTree (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e)
    (e : Fin (m + 1) × Fin (m + 1)) :
    (spans 0 (dissectionTree D μ (0, Fin.last m))).count (e.1.val, e.2.val) =
      μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0 := by
  rw [spans, treeSum_dissectionTree_root _ hm hD hμ, Multiset.count_sum', sum_eq_single e]
  · rw [weight, Multiset.count_add, Multiset.count_nsmul]
    split_ifs <;> simp
  · intro x _ hx
    have : (e.1.val, e.2.val) ≠ (x.1.val, x.2.val) := fun h ↦ hx <| by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)
    rw [weight, Multiset.count_add, Multiset.count_nsmul]
    split_ifs <;> simp [this]
  · simp

/-- The tree of a dissection of the `(m + 1)`-gon has `m` leaves. -/
private theorem leafCount_dissectionTree_root (hm : 2 ≤ m) (hD : IsDissection (m + 1) D) :
    (dissectionTree D μ (0, Fin.last m)).leafCount = m :=
  (leafCount_dissectionTree hD (Fin.lt_def.2 (by simp; omega))).trans (by simp)

/-- The vertices of the tree of a dissection of the `(m + 1)`-gon are its `m` leaves and one vertex
for each region. -/
private theorem size_dissectionTree (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) :
    (dissectionTree D μ (0, Fin.last m)).size = m + regionCount D μ := by
  have hsum := μ.sum_fintype (fun _ j ↦ j) fun _ ↦ rfl
  rw [← countP_ne_zero_degrees_add_leafCount, ← treeSum_one _ 0,
    treeSum_dissectionTree_root _ hm hD hμ, leafCount_dissectionTree_root hm hD, regionCount_def,
    ← card_filter_mem_or_isRootSide hD, hsum]
  simp only [weight, sum_add_distrib, smul_eq_mul, mul_one, card_filter]
  omega

/-- The tree of a dissection is an `S`-tree if and only if the dissection is an `S`-dissection. -/
private theorem isSTree_dissectionTree_iff (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) :
    (dissectionTree D μ (0, Fin.last m)).IsSTree S ↔ IsSDissection S (m + 1) D μ := by
  classical
  rw [← treeSum_eq_zero_iff S _ 0, treeSum_dissectionTree_root _ hm hD hμ, sum_eq_zero_iff,
    isSDissection_iff]
  have hcard : ∀ c, c ∈ D ∨ IsRootSide (m + 1) c →
      ((∃ k ∈ S, #(regionVertices D c) = k + 1) ↔ #(regionVertices D c) - 1 ∈ S) := by
    intro c hc
    have := hD.three_le_card_regionVertices (by omega) hc
    refine ⟨fun ⟨k, hk, h⟩ ↦ by simpa [h] using hk, fun h ↦ ⟨_, h, by omega⟩⟩
  simp only [mem_univ, true_imp_iff, weight, Nat.add_eq_zero_iff, smul_eq_mul, mul_eq_zero,
    ite_eq_left_iff, one_ne_zero, imp_false, not_not, ne_eq, ite_eq_right_iff]
  rw [forall_and]
  refine ⟨fun h ↦ ⟨hD, hμ, fun c hc ↦ (hcard c hc).2 (h.2 c hc), fun h0 ↦ ?_⟩,
    fun h ↦ ⟨fun e ↦ ?_, fun c hc ↦ (hcard c hc).1 (h.2.2.1 c hc)⟩⟩
  · obtain ⟨e, he⟩ := Finsupp.ne_iff.1 h0
    exact (h.1 e).resolve_left he
  · refine or_iff_not_imp_left.2 fun he ↦ h.2.2.2 ?_
    rintro rfl
    exact he rfl

/-- The diagonals of a dissection are determined by the numbers of internal vertices that span each
chord. -/
private theorem subset_of_count_eq (hD : IsDissection (m + 1) D)
    (hμ' : ∀ e ∈ μ'.support, e ∈ D' ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e)
    (h : ∀ e, (μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0) =
      μ' e + if e ∈ D' ∨ IsRootSide (m + 1) e then 1 else 0) : D ⊆ D' := by
  intro e he
  have hdiag := hD.isDiagonal he
  have hroot : ¬IsRootSide (m + 1) e := fun h ↦ h.not_isDiagonal hdiag
  by_contra he'
  have h0 : μ' e ≠ 0 := by
    have := h e
    simp only [he, he', hroot, or_false, ite_true, ite_false] at this
    omega
  exact ((hμ' e (Finsupp.mem_support_iff.2 h0)).resolve_left he').elim
    (fun h ↦ h.not_isDiagonal hdiag) hroot

/-- The chords spanned by the internal vertices of a plane tree with `m ≥ 2` leaves are those of a
dissection of the `(m + 1)`-gon. -/
private theorem exists_add_ite_eq_count_spans (hm : 2 ≤ m) {t : PlaneTree Unit}
    (ht : t.leafCount = m) :
    ∃ (D : Finset (Fin (m + 1) × Fin (m + 1))) (μ : Fin (m + 1) × Fin (m + 1) →₀ ℕ),
      IsDissection (m + 1) D ∧
        (∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) ∧
          ∀ e, (μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0) =
            (spans 0 t).count (e.1.val, e.2.val) := by
  classical
  have hM := isNoncrossing_spans t 0
  rw [ht, zero_add] at hM
  set D : Finset (Fin (m + 1) × Fin (m + 1)) :=
    univ.filter fun e ↦ IsDiagonal (m + 1) e ∧ (e.1.val, e.2.val) ∈ spans 0 t with hDdef
  set μ : Fin (m + 1) × Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun e ↦
    (spans 0 t).count (e.1.val, e.2.val) - if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0 with hμdef
  have hD : IsDissection (m + 1) D := by
    refine isDissection_iff.2 ⟨fun d hd ↦ (mem_filter.1 hd).2.1, fun d hd e he h ↦ ?_⟩
    have h₁ := hM.2 _ (mem_filter.1 hd).2.2 _ (mem_filter.1 he).2.2
    have h₂ := hM.2 _ (mem_filter.1 he).2.2 _ (mem_filter.1 hd).2.2
    exact ((crosses_iff _ _).1 h).elim h₁ h₂
  have hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e := by
    intro e he
    have hmem : (e.1.val, e.2.val) ∈ spans 0 t := by
      by_contra h
      exact Finsupp.mem_support_iff.1 he (by simp [hμdef, Multiset.count_eq_zero_of_notMem h])
    rcases isSide_or_isRootSide_or_isDiagonal (Fin.lt_def.2 (hM.1 _ hmem).2.1) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (mem_filter.2 ⟨mem_univ e, h, hmem⟩)
  have hroot : (0, m) ∈ spans 0 t := by
    obtain ⟨u, ts⟩ := t
    have hts : ts ≠ [] := by
      rintro rfl
      rw [← leaf_def, leafCount_leaf] at ht
      omega
    simp [spans, treeSum_node _ _ hts, ht]
  refine ⟨D, μ, hD, hμ, fun e ↦ ?_⟩
  simp only [hμdef, Finsupp.equivFunOnFinite_symm_apply_apply]
  refine Nat.sub_add_cancel ?_
  split_ifs with h
  · refine Multiset.one_le_count_iff_mem.2 (h.elim (fun h ↦ (mem_filter.1 h).2.2) fun h ↦ ?_)
    rw [isRootSide_iff_eq] at h
    simpa [h] using hroot
  · exact Nat.zero_le _

/-- Every plane tree with `m ≥ 2` leaves is the tree of a dissection of the `(m + 1)`-gon. -/
private theorem exists_dissectionTree_eq (hm : 2 ≤ m) {t : PlaneTree Unit}
    (ht : t.leafCount = m) :
    ∃ (D : Finset (Fin (m + 1) × Fin (m + 1))) (μ : Fin (m + 1) × Fin (m + 1) →₀ ℕ),
      IsDissection (m + 1) D ∧
        (∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) ∧
          dissectionTree D μ (0, Fin.last m) = t := by
  obtain ⟨D, μ, hD, hμ, hcount⟩ := exists_add_ite_eq_count_spans hm ht
  refine ⟨D, μ, hD, hμ, ?_⟩
  have hleaf := leafCount_dissectionTree_root (μ := μ) hm hD
  have hM := isNoncrossing_spans t 0
  have hM' := isNoncrossing_spans (dissectionTree D μ (0, Fin.last m)) 0
  rw [ht, zero_add] at hM
  rw [hleaf, zero_add] at hM'
  have hspans : spans 0 (dissectionTree D μ (0, Fin.last m)) = spans 0 t := by
    refine Multiset.ext.2 fun x ↦ ?_
    by_cases hx : x.1 < m + 1 ∧ x.2 < m + 1
    · exact (count_spans_dissectionTree hm hD hμ (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩)).trans (hcount _)
    · rw [Multiset.count_eq_zero_of_notMem fun h ↦ hx ?_,
        Multiset.count_eq_zero_of_notMem fun h ↦ hx ?_]
      · have := hM.1 x h
        omega
      · have := hM'.1 x h
        omega
  exact List.singleton_injective (eq_of_forestSpans_eq [_] [t] 0 (by simp [hleaf, ht])
    (by simpa [forestSpans, forestSum_cons, forestSum_nil] using hspans))

/-- **The tree of a dissection** (Stanley, *Enumerative Combinatorics* 2, Proposition 6.2.1 (vi)).
For `m ≥ 2`, sending a dissection to its tree is a bijection from the `S`-dissections of the convex
`(m + 1)`-gon with `r` regions onto the plane `S`-trees with `m + r` vertices, of which `m` are
leaves. The other `r` vertices correspond to the regions. -/
theorem bijOn_dissectionTree (S : Set ℕ) (hm : 2 ≤ m) (r : ℕ) :
    Set.BijOn
      (fun p : Finset (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1) →₀ ℕ) ↦
        dissectionTree p.1 p.2 (0, Fin.last m))
      {p | IsSDissection S (m + 1) p.1 p.2 ∧ regionCount p.1 p.2 = r} (sTrees S (m + r) m) := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq h ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hS, hr⟩ := hp
    have hD := (isSDissection_iff.1 hS).1
    have hμ := (isSDissection_iff.1 hS).2.1
    exact mem_sTrees_iff.2 ⟨(isSTree_dissectionTree_iff hm hD hμ).2 hS,
      by rw [size_dissectionTree hm hD hμ, hr], leafCount_dissectionTree_root hm hD⟩
  · obtain ⟨hp, -⟩ := hp
    obtain ⟨hq, -⟩ := hq
    obtain ⟨D, μ⟩ := p
    obtain ⟨D', μ'⟩ := q
    have h₁ := (isSDissection_iff.1 hp).2.1
    have h₂ := (isSDissection_iff.1 hq).2.1
    have hcount : ∀ e, (μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0) =
        μ' e + if e ∈ D' ∨ IsRootSide (m + 1) e then 1 else 0 := fun e ↦ by
      rw [← count_spans_dissectionTree hm hp.isDissection h₁,
        ← count_spans_dissectionTree hm hq.isDissection h₂]
      exact congrArg (fun t ↦ (spans 0 t).count (e.1.val, e.2.val)) h
    obtain rfl : D = D' := Finset.Subset.antisymm
      (subset_of_count_eq hp.isDissection h₂ hcount)
      (subset_of_count_eq hq.isDissection h₁ fun e ↦ (hcount e).symm)
    exact Prod.ext rfl (Finsupp.ext fun e ↦ add_right_cancel (hcount e))
  · obtain ⟨hS, hn, hl⟩ := mem_sTrees_iff.1 ht
    obtain ⟨D, μ, hD, hμ, rfl⟩ := exists_dissectionTree_eq hm hl
    refine ⟨(D, μ), ⟨(isSTree_dissectionTree_iff hm hD hμ).1 hS, ?_⟩, rfl⟩
    rw [size_dissectionTree hm hD hμ] at hn
    exact Nat.add_left_cancel hn

/-- For `m ≥ 2`, the convex `(m + 1)`-gon has as many `S`-dissections with `r` regions as there are
plane `S`-trees with `m` leaves and `r` internal vertices. -/
theorem card_sDissections (S : Set ℕ) (hm : 2 ≤ m) (r : ℕ) :
    Nat.card {p : Finset (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1) →₀ ℕ) //
        IsSDissection S (m + 1) p.1 p.2 ∧ regionCount p.1 p.2 = r} =
      Nat.card (sTrees S (m + r) m) :=
  Nat.card_congr (bijOn_dissectionTree S hm r).equiv

end Root

end Polygon

end TauCeti
