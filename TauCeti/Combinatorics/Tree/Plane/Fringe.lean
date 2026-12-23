/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Weight
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.Tree.Plane.Vervaat

/-!
# Fringe subtrees of plane trees

The fringe subtree of a plane tree `t` at a vertex `v` consists of `v` and its descendants. This
file lists the fringe subtrees of `t`, counts those equal to a given tree, and sums a function over
them. These sums are the additive functionals of `t`: the number of leaves, the number of vertices
with a given number of children and the total path length are examples.

The depth-first word of `t` contains the words of its fringe subtrees as blocks: the word of the
fringe subtree at the `i`-th vertex starts at position `i`. It is the only tree word that does, and
this remains true when the word of `t` is read cyclically. The word does not record the labels, so
it determines the tree only for unlabelled trees, that is, for `PlaneTree Unit`. For unlabelled
trees `s` and `t`, the `i`-th fringe subtree of `t` is therefore `s` exactly when the word of `t`,
read cyclically from position `i`, starts with the word of `s`
(`TauCeti.PlaneTree.getElem_fringeSubtrees_eq_iff_prefix_rotate`), and the number of fringe subtrees
equal to `s` is the number of indices `i` with this property. Through the bijection between
unlabelled trees with a marked index and words, the sum of these numbers over the unlabelled trees
with `n` vertices, weighted by a product weight, becomes a sum over words
(`TauCeti.PlaneTree.tsum_weight_mul_fringeCount`).

## Main definitions

* `TauCeti.PlaneTree.fringeSubtrees t`: the fringe subtrees of `t`, in depth-first order of their
  roots.
* `TauCeti.PlaneTree.fringeCount s t`: the number of vertices of `t` whose fringe subtree is `s`.
* `TauCeti.PlaneTree.fringeSum f t`: the sum of `f` over the fringe subtrees of `t`.

## Main results

* `TauCeti.PlaneTree.fringeSum_node`: the recursion of an additive functional over the children of
  the root.
* `TauCeti.PlaneTree.fringeSum_eq_finsum`: `fringeSum f t = ∑ s, fringeCount s t • f s`.
* `TauCeti.PlaneTree.fringeCount_eq_card_filter_prefix_rotate`: the cyclic form of the count, for
  unlabelled trees.
* `TauCeti.PlaneTree.tsum_weight_mul_fringeCount`: the weighted sum of the counts over the
  unlabelled trees with `n` vertices.

## References

* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1 (2013), (1.1),
  (1.3), (1.5) and (1.6), pp. 1–2, (4.4)–(4.7), p. 14, and (5.3), p. 16.
* I. Kortchemski, *random-trees-lean* v1.0.1, modules `BGW.Tree.FringeWalk` and
  `BGW.Tree.FringeWeight`, theorems `BGW.PlaneTree.take_rotate_increments_fringe` and
  `BGW.PlaneTree.tsum_weight_fringeSum`: an earlier Lean formalization, in a different encoding of
  plane trees, of the cyclic block of a fringe subtree and of the weighted sum over trees. The
  proofs here are not adapted from it.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

variable {α : Type*}

namespace PlaneTree

/-! ### The list of fringe subtrees -/

/-- The fringe subtrees of a plane tree, one for each vertex, listed in the depth-first order of
their roots. -/
def fringeSubtrees (t : PlaneTree α) : List (PlaneTree α) := t.vertices.filterMap t.fringe?

/-- The list of fringe subtrees as a traversal of the vertices in depth-first order. -/
theorem fringeSubtrees_def (t : PlaneTree α) :
    t.fringeSubtrees = t.vertices.filterMap t.fringe? := (rfl)

/-- The entries of `t.fringeSubtrees` are the values of `t.fringe?` along `t.vertices`. -/
theorem map_some_fringeSubtrees (t : PlaneTree α) :
    t.fringeSubtrees.map some = t.vertices.map t.fringe? := by
  rw [fringeSubtrees, List.map_filterMap, ← List.filterMap_eq_map]
  refine List.filterMap_congr rfl fun u hu ↦ ?_
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (mem_vertices_iff_isSome_fringe?.1 hu)
  simp [hs]

/-- A plane tree has one fringe subtree for each vertex. -/
@[simp] theorem length_fringeSubtrees (t : PlaneTree α) : t.fringeSubtrees.length = t.size := by
  rw [← length_vertices, ← List.length_map (f := some), map_some_fringeSubtrees, List.length_map]

/-- The `i`-th fringe subtree is the one rooted at the `i`-th vertex in depth-first order. -/
theorem fringe?_getElem_vertices (t : PlaneTree α) {i : ℕ} (hi : i < t.vertices.length) :
    t.fringe? t.vertices[i] =
      some (t.fringeSubtrees[i]'(by rwa [length_fringeSubtrees, ← length_vertices])) := by
  have h := congrArg (·[i]?) t.map_some_fringeSubtrees
  have hi' : i < t.fringeSubtrees.length := by rwa [length_fringeSubtrees, ← length_vertices]
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
    Option.map_some, Option.some.injEq] using h.symm

/-- The fringe subtrees are the values of `t.fringe?`. -/
theorem mem_fringeSubtrees_iff {s t : PlaneTree α} :
    s ∈ t.fringeSubtrees ↔ ∃ u, t.fringe? u = some s := by
  rw [fringeSubtrees, List.mem_filterMap]
  exact ⟨fun ⟨u, _, h⟩ ↦ ⟨u, h⟩, fun ⟨u, h⟩ ↦ ⟨u, mem_vertices_of_fringe?_eq_some h, h⟩⟩

/-- The fringe subtrees of `node a ts` are the tree itself and those of its children. -/
@[simp] theorem fringeSubtrees_node (a : α) (ts : PlaneForest α) :
    (node a ts).fringeSubtrees = node a ts :: ts.flatMap fringeSubtrees := by
  apply List.map_injective_iff.2 (Option.some_injective _)
  rw [map_some_fringeSubtrees, vertices_node, List.map_cons, map_fringe?_verticesFrom,
    fringe?_nil, List.map_cons, List.map_flatMap]
  simp only [map_some_fringeSubtrees]

/-- A leaf is its only fringe subtree. -/
@[simp] theorem fringeSubtrees_leaf (a : α) : (leaf a).fringeSubtrees = [leaf a] := by
  simp [leaf_def]

/-- A fringe subtree has at most as many vertices as the whole tree. -/
theorem size_le_size_of_mem_fringeSubtrees {s t : PlaneTree α} (h : s ∈ t.fringeSubtrees) :
    s.size ≤ t.size := by
  obtain ⟨u, hu⟩ := mem_fringeSubtrees_iff.1 h
  exact size_le_size_of_fringe?_eq_some hu

/-! ### Additive functionals -/

/-- The additive functional `∑_{v ∈ t} f (t_v)` with toll function `f`: the sum of `f` over the
fringe subtrees of `t`, in depth-first order (Janson, (1.3)). -/
def fringeSum {M : Type*} [AddMonoid M] (f : PlaneTree α → M) (t : PlaneTree α) : M :=
  (t.fringeSubtrees.map f).sum

section FringeSum

variable {M : Type*} [AddMonoid M]

/-- The additive functional is the sum of the toll function over the list of fringe subtrees. -/
theorem fringeSum_def (f : PlaneTree α → M) (t : PlaneTree α) :
    fringeSum f t = (t.fringeSubtrees.map f).sum := (rfl)

/-- The additive functional as a sum over the vertices. -/
theorem fringeSum_eq_sum_map_vertices (f : PlaneTree α → M) (t : PlaneTree α) :
    fringeSum f t = (t.vertices.map fun u ↦ (t.fringe? u).elim 0 f).sum := by
  have h := congrArg (List.map fun o : Option (PlaneTree α) ↦ o.elim 0 f)
    t.map_some_fringeSubtrees
  simp only [List.map_map, Function.comp_def, Option.elim_some] at h
  rw [fringeSum_def, h]

/-- The recursion of an additive functional over the children of the root (Janson, (1.6)). -/
@[simp] theorem fringeSum_node (f : PlaneTree α → M) (a : α) (ts : PlaneForest α) :
    fringeSum f (node a ts) = f (node a ts) + (ts.map (fringeSum f)).sum := by
  rw [fringeSum_def, fringeSubtrees_node]
  simp [List.flatMap_def, List.map_flatten, List.sum_flatten, Function.comp_def, ← fringeSum_def]

@[simp] theorem fringeSum_leaf (f : PlaneTree α → M) (a : α) :
    fringeSum f (leaf a) = f (leaf a) := by
  simp [fringeSum_def]

end FringeSum

/-! ### Counting fringe subtrees -/

open Classical in
/-- The number of vertices of `t` whose fringe subtree is `s` (Janson, (1.1)). -/
noncomputable def fringeCount (s t : PlaneTree α) : ℕ := t.fringeSubtrees.count s

/-- The count of fringe subtrees equal to `s`, for any decidable equality of trees. -/
theorem fringeCount_eq_count [DecidableEq (PlaneTree α)] (s t : PlaneTree α) :
    s.fringeCount t = t.fringeSubtrees.count s := by
  rw [fringeCount]
  congr!

/-- The count of fringe subtrees equal to `s` as a count of vertices. -/
theorem fringeCount_eq_countP_vertices (s t : PlaneTree α)
    [DecidablePred fun u ↦ t.fringe? u = some s] :
    s.fringeCount t = t.vertices.countP fun u ↦ t.fringe? u = some s := by
  classical
  have h := congrArg (List.countP fun o ↦ o = some s) t.map_some_fringeSubtrees
  simp only [List.countP_map, Function.comp_def, Option.some.injEq] at h
  rw [fringeCount_eq_count, List.count_eq_countP]
  convert h using 1
  congr!

/-- The number of fringe subtrees equal to `s` is the additive functional of the indicator of
`s`. -/
theorem fringeCount_eq_fringeSum [DecidableEq (PlaneTree α)] (s t : PlaneTree α) :
    s.fringeCount t = fringeSum (fun r ↦ if r = s then 1 else 0) t := by
  rw [fringeCount_eq_count, fringeSum_def,
    List.sum_map_eq_nsmul_single s _ fun r hr _ ↦ ite_eq_right hr]
  simp

/-- The recursion of the number of fringe subtrees equal to `s` over the children of the root. -/
@[simp] theorem fringeCount_node (s : PlaneTree α) (a : α) (ts : PlaneForest α)
    [Decidable (node a ts = s)] :
    s.fringeCount (node a ts) =
      (if node a ts = s then 1 else 0) + (ts.map s.fringeCount).sum := by
  classical
  have h : s.fringeCount = fringeSum fun r ↦ if r = s then 1 else 0 :=
    funext (fringeCount_eq_fringeSum s)
  rw [h, fringeSum_node]
  congr!

/-- A tree with at most as many vertices as `s` has one fringe subtree equal to `s` if it is `s`,
and none otherwise. -/
theorem fringeCount_of_size_le {s t : PlaneTree α} [Decidable (t = s)] (h : t.size ≤ s.size) :
    s.fringeCount t = if t = s then 1 else 0 := by
  classical
  obtain ⟨a, ts⟩ := t
  rw [fringeCount_node, List.sum_eq_zero, Nat.add_zero]
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
  rw [fringeCount_eq_count, List.count_eq_zero]
  intro hs
  have := size_lt_size_of_mem (a := a) ht
  have := size_le_size_of_mem_fringeSubtrees hs
  omega

/-- The only fringe subtree of `t` equal to `t` is the one at the root. -/
@[simp] theorem fringeCount_self (t : PlaneTree α) : t.fringeCount t = 1 := by
  classical
  simp [fringeCount_of_size_le le_rfl]

@[simp] theorem fringeCount_leaf (s : PlaneTree α) (a : α) [Decidable (leaf a = s)] :
    s.fringeCount (leaf a) = if leaf a = s then 1 else 0 :=
  fringeCount_of_size_le (by simpa using Nat.one_le_iff_ne_zero.2 s.size_pos.ne')

/-- A tree has no fringe subtree with more vertices than itself. -/
theorem fringeCount_eq_zero_of_size_lt {s t : PlaneTree α} (h : t.size < s.size) :
    s.fringeCount t = 0 := by
  classical
  rw [fringeCount_of_size_le h.le, ite_eq_right]
  rintro rfl
  exact lt_irrefl _ h

/-- There are at most as many fringe subtrees equal to `s` as vertices. -/
theorem fringeCount_le_size (s t : PlaneTree α) : s.fringeCount t ≤ t.size := by
  classical
  rw [fringeCount_eq_count, ← length_fringeSubtrees]
  exact List.count_le_length

/-- An additive functional is the sum of its toll function weighted by the numbers of fringe
subtrees (Janson, (1.5)). Only the fringe subtrees of `t` contribute. -/
theorem fringeSum_eq_finsum {M : Type*} [AddCommMonoid M] (f : PlaneTree α → M)
    (t : PlaneTree α) : fringeSum f t = ∑ᶠ s, s.fringeCount t • f s := by
  classical
  simpa only [fringeSum_def, fringeCount_eq_count, Multiset.coe_count, Multiset.map_coe,
    Multiset.sum_coe] using (Multiset.finsum_count_nsmul_eq_sum_map (↑t.fringeSubtrees) f).symm

/-! ### Fringe subtrees as blocks of the depth-first word -/

/-- In the word of a forest, the word of the `i`-th fringe subtree starts at position `i`. -/
private theorem exists_getElem?_flatMap_fringeSubtrees (f : PlaneForest α) {i : ℕ}
    (hi : i < f.size) :
    ∃ s, (f.flatMap fringeSubtrees)[i]? = some s ∧
      s.degrees <+: (PlaneForest.degrees f).drop i := by
  induction hn : f.size using Nat.strong_induction_on generalizing f i with
  | _ n ih =>
    obtain _ | ⟨⟨a, ts⟩, f⟩ := f
    · simp at hi
    · cases i with
      | zero => exact ⟨node a ts, by simp, by simp⟩
      | succ i =>
        have hi' : i < PlaneForest.size (ts ++ f) := by
          simp only [PlaneForest.size_def, List.map_cons, List.sum_cons, size_node,
            List.map_append, List.sum_append] at hi ⊢
          omega
        obtain ⟨s, hs, hp⟩ :=
          ih _ (hn ▸ PlaneForest.size_append_lt_size_node_cons a ts f) (ts ++ f) hi' rfl
        refine ⟨s, by simpa using hs, ?_⟩
        rwa [PlaneForest.degrees_node_cons, List.drop_succ_cons]

/-- The word of the `i`-th fringe subtree is a block of the word of the tree, starting at
position `i`. -/
theorem degrees_getElem_fringeSubtrees_prefix (t : PlaneTree α) {i : ℕ}
    (hi : i < t.fringeSubtrees.length) :
    t.fringeSubtrees[i].degrees <+: t.degrees.drop i := by
  obtain ⟨s, hs, hp⟩ := exists_getElem?_flatMap_fringeSubtrees [t] (i := i) (by simpa using hi)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_eq_getElem hi,
    Option.some.injEq] at hs
  simpa [hs] using hp

/-- A word extending the block of the `i`-th fringe subtree starts with the word of no other
tree. -/
private theorem getElem_fringeSubtrees_eq_iff_of_prefix {s t : PlaneTree Unit} {i : ℕ}
    (hi : i < t.fringeSubtrees.length) {w : List ℕ} (hw : t.degrees.drop i <+: w) :
    t.fringeSubtrees[i] = s ↔ s.degrees <+: w := by
  have hp := (t.degrees_getElem_fringeSubtrees_prefix hi).trans hw
  refine ⟨fun h ↦ h ▸ hp, fun h ↦ degrees_injective ?_⟩
  rcases List.prefix_or_prefix_of_prefix hp h with h' | h'
  · exact (isForestCode_degrees _).eq_of_prefix (isForestCode_degrees _) h'
  · exact ((isForestCode_degrees _).eq_of_prefix (isForestCode_degrees _) h').symm

/-- The `i`-th fringe subtree is `s` exactly when the word of `s` is a block of the word of the
tree starting at position `i` (Janson, (4.5)). -/
theorem getElem_fringeSubtrees_eq_iff_prefix_drop {s t : PlaneTree Unit} {i : ℕ}
    (hi : i < t.fringeSubtrees.length) :
    t.fringeSubtrees[i] = s ↔ s.degrees <+: t.degrees.drop i :=
  getElem_fringeSubtrees_eq_iff_of_prefix hi List.prefix_rfl

/-- The `i`-th fringe subtree is `s` exactly when the word of the tree, read cyclically from
position `i`, starts with the word of `s`. A block that wraps around the end is never the word of
a tree (Janson, after (4.6)). -/
theorem getElem_fringeSubtrees_eq_iff_prefix_rotate {s t : PlaneTree Unit} {i : ℕ}
    (hi : i < t.fringeSubtrees.length) :
    t.fringeSubtrees[i] = s ↔ s.degrees <+: t.degrees.rotate i := by
  refine getElem_fringeSubtrees_eq_iff_of_prefix hi ?_
  rw [List.rotate_eq_drop_append_take (by simpa using hi.le)]
  exact List.prefix_append _ _

/-- The number of fringe subtrees equal to `s` is the number of indices at which the word of the
tree, read cyclically, starts with the word of `s` (Janson, (4.6)). -/
theorem fringeCount_eq_card_filter_prefix_rotate (s t : PlaneTree Unit) :
    s.fringeCount t = #{i ∈ range t.size | s.degrees <+: t.degrees.rotate i} := by
  classical
  rw [fringeCount_eq_fringeSum, fringeSum_def, ← Fin.sum_univ_fun_getElem, card_filter,
    ← length_fringeSubtrees t, Finset.sum_range]
  simp only [getElem_fringeSubtrees_eq_iff_prefix_rotate]

/-! ### The weighted sum over the trees of a given size -/

/-- The words of length `n` with letter sum `n - 1` that start with the word of `s` are the word
of `s` followed by a word of length `n - |s|` with letter sum `n - |s|`. -/
private theorem tsum_prefix_degrees_eq (w : ℕ → ℝ≥0∞) {n : ℕ} {s : PlaneTree Unit}
    (hs : s.size ≤ n) :
    (∑' u : {u : List ℕ // u.length = n ∧ u.sum + 1 = n},
        if s.degrees <+: u.val then (u.val.map w).prod else 0) =
      s.weight w * ∑' x : {x : Fin (n - s.size) → ℕ // ∑ i, x i = n - s.size},
        ∏ i, w (x.val i) := by
  have hdeg := s.sum_degrees_add_one
  let e (x : {x : Fin (n - s.size) → ℕ // ∑ i, x i = n - s.size}) :
      {u : List ℕ // u.length = n ∧ u.sum + 1 = n} :=
    ⟨s.degrees ++ List.ofFn x.val, by simp; omega, by
      rw [List.sum_append, List.sum_ofFn, x.property]; omega⟩
  have he : Function.Injective e := fun x y hxy ↦
    Subtype.ext (List.ofFn_injective (List.append_cancel_left (congrArg Subtype.val hxy)))
  rw [← ENNReal.tsum_mul_left, ← he.tsum_eq]
  · refine tsum_congr fun x ↦ ?_
    simp [e, weight_def, List.prod_ofFn]
  · rintro ⟨u, hlen, hsum⟩ hu
    obtain ⟨v, rfl⟩ : s.degrees <+: u := by
      by_contra h
      simp [h] at hu
    rw [List.length_append, length_degrees] at hlen
    rw [List.sum_append] at hsum
    obtain ⟨x, rfl⟩ : ∃ x : Fin (n - s.size) → ℕ, List.ofFn x = v :=
      ⟨_, (List.ofFn_congr (by omega) v.get).symm.trans (List.ofFn_get v)⟩
    exact ⟨⟨x, by rw [← List.sum_ofFn]; omega⟩, rfl⟩

/-- For a product weight and a tree `s` with at most `n` vertices, the sum over the trees `t` with
`n` vertices of the weight of `t` times the number of fringe subtrees of `t` equal to `s` is the
weight of `s` times the sum of the weights of the words of length `n - |s|` with letter sum
`n - |s|` (Janson, (4.7) and (5.3), for probability weights). -/
theorem tsum_weight_mul_fringeCount (w : ℕ → ℝ≥0∞) {n : ℕ} {s : PlaneTree Unit}
    (hs : s.size ≤ n) :
    ∑' t : {t : PlaneTree Unit // t.size = n}, t.val.weight w * s.fringeCount t.val =
      s.weight w * ∑' x : {x : Fin (n - s.size) → ℕ // ∑ i, x i = n - s.size},
        ∏ i, w (x.val i) := by
  rw [← tsum_prefix_degrees_eq w hs, ← (markedTreeEquivRotatedDegrees n).tsum_eq,
    tsum_prod']
  refine tsum_congr fun t ↦ ?_
  rw [tsum_fintype, fringeCount_eq_card_filter_prefix_rotate, t.property, card_filter,
    Finset.sum_range, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [weight_def, List.map_rotate, List.prod_rotate]

end PlaneTree

end TauCeti
