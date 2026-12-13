/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD

/-!
# The height function of plane trees and forests

The height function of a plane tree lists the depths of its vertices in depth-first order; that
of a plane forest lists those of its trees one after another, so that each root has depth `0`.
This file defines

* `TauCeti.PlaneTree.heights` and `TauCeti.PlaneForest.heights`, these lists of depths.

They are the depths of the Ulam–Harris addresses `TauCeti.PlaneTree.vertices`
(`TauCeti.PlaneTree.heights_eq_map_length_vertices`), so the height of a tree is the largest
term of its height function (`TauCeti.PlaneTree.foldr_max_heights`) and the generation sizes
count its terms (`TauCeti.PlaneTree.count_heights`).

The main results express the height function through the Łukasiewicz path `W` of the
depth-first word of numbers of children (Le Gall, Proposition 1.2): for `n` below the number of
vertices, `H_n` is the number of indices `j < n` with `W_j = min_{j ≤ l ≤ n} W_l`. This is
`TauCeti.PlaneForest.heights_getD_eq` for forests and `TauCeti.PlaneTree.heights_getD_eq` for
trees. Through it, the height function of a forest of independent Bienaymé–Galton–Watson trees is
a functional of a random walk, the form in which its scaling limits are studied.

## Implementation notes

The forest formula is proved by induction on `n`, removing the first root. For a forest whose
first tree is `node a ts`, the word is `ts.length` followed by the word of `ts ++ f`, and the
height function at `n + 1` is that of `ts ++ f` at `n`, raised by one exactly when `n` falls in
`ts`. On the path side, an index `j + 1` is counted for the word exactly when `j` is counted for
`ts ++ f`, and the index `0` is counted exactly when the path of `ts ++ f` stays above
`-ts.length` up to time `n`, that is, when `n` falls in `ts`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1,
  Proposition 1.2, p. 250.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), (2.4), p. 45.
-/

public section

namespace TauCeti

variable {α : Type*}

mutual
/-- The height function of a plane tree: the depths of its vertices in depth-first order, the
root at depth `0` followed by the depths in the subtrees of its children, each raised by one. -/
def PlaneTree.heights : PlaneTree α → List ℕ
  | .node _ ts => 0 :: (PlaneForest.heights ts).map (· + 1)
/-- The height function of a plane forest: the height functions of its trees, one after another,
so that each root has depth `0`. -/
def PlaneForest.heights : PlaneForest α → List ℕ
  | [] => []
  | t :: ts => t.heights ++ PlaneForest.heights ts
end

namespace PlaneForest

@[simp] theorem heights_nil : heights ([] : PlaneForest α) = [] := by
  rw [heights]

@[simp] theorem heights_cons (t : PlaneTree α) (f : PlaneForest α) :
    heights (t :: f) = t.heights ++ heights f := by
  rw [heights]

/-- The height function of a forest is the concatenation of those of its trees. -/
theorem heights_eq_flatMap (f : PlaneForest α) : heights f = f.flatMap PlaneTree.heights := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

@[simp] theorem heights_append (f g : PlaneForest α) :
    heights (f ++ g) = heights f ++ heights g := by
  simp only [heights_eq_flatMap, List.flatMap_append]

theorem heights_singleton (t : PlaneTree α) : heights [t] = t.heights := by
  simp

end PlaneForest

namespace PlaneTree

@[simp] theorem heights_node (a : α) (ts : PlaneForest α) :
    (node a ts).heights = 0 :: (PlaneForest.heights ts).map (· + 1) := by
  rw [heights]

@[simp] theorem heights_leaf (a : α) : (leaf a).heights = [0] := by
  simp [leaf_def]

/-- The height function of a tree starts with the depth `0` of the root. -/
@[simp] theorem head?_heights (t : PlaneTree α) : t.heights.head? = some 0 := by
  cases t
  simp

/-- The depths of the addresses of a forest whose trees are numbered from `i` are the terms of
its height function raised by one, provided the height function of each tree lists the depths of
its addresses. -/
private theorem map_length_verticesFrom {ts : PlaneForest α}
    (h : ∀ t ∈ ts, t.heights = t.vertices.map List.length) (i : ℕ) :
    (PlaneForest.verticesFrom ts i).map List.length = (PlaneForest.heights ts).map (· + 1) := by
  induction ts generalizing i with
  | nil => simp
  | cons t ts ih =>
    simp [h t List.mem_cons_self, ih (fun s hs ↦ h s (List.mem_cons_of_mem t hs)),
      Function.comp_def]

/-- The height function of a tree lists the depths of its Ulam–Harris addresses, in depth-first
order. -/
theorem heights_eq_map_length_vertices (t : PlaneTree α) :
    t.heights = t.vertices.map List.length := by
  induction t with
  | step a ts ih => simp [map_length_verticesFrom ih]

/-- A tree has one term in its height function for each of its vertices. -/
@[simp] theorem length_heights (t : PlaneTree α) : t.heights.length = t.size := by
  rw [heights_eq_map_length_vertices, List.length_map, length_vertices]

/-- The number of terms `h` of the height function of a tree is its generation size at `h`. -/
theorem count_heights (t : PlaneTree α) (h : ℕ) : t.heights.count h = t.generationSize h := by
  rw [heights_eq_map_length_vertices, List.count_eq_countP, List.countP_map,
    generationSize_eq_countP]
  simp only [Function.comp_def, beq_eq_decide]

/-- The height of a tree is the largest term of its height function. -/
theorem foldr_max_heights (t : PlaneTree α) : t.heights.foldr max 0 = t.height := by
  rw [heights_eq_map_length_vertices, ← Nat.bot_eq_zero]
  refine le_antisymm (List.max_le_of_forall_le _ _ ?_) ?_
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun u hu ↦ length_le_height hu
  · obtain ⟨u, hu, hlen⟩ := exists_mem_vertices_length_eq_height t
    exact List.le_max_of_le (List.mem_map_of_mem hu) hlen.ge

end PlaneTree

namespace PlaneForest

/-- A forest has one term in its height function for each of its vertices. -/
@[simp] theorem length_heights (f : PlaneForest α) : (heights f).length = f.size := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

/-- Removing the first root: past the root of `node a ts`, the height function of
`node a ts :: f` is that of `ts ++ f`, raised by one inside the subtrees of the children `ts`. -/
private theorem getD_heights_node_cons_succ (a : α) (ts f : PlaneForest α) (n : ℕ) :
    (heights (.node a ts :: f)).getD (n + 1) 0 =
      (heights (ts ++ f)).getD n 0 + if n < size ts then 1 else 0 := by
  simp only [heights_cons, PlaneTree.heights_node, heights_append, List.cons_append,
    List.getD_cons_succ]
  split_ifs with h
  · have hm : n < ((heights ts).map (· + 1)).length := by simpa using h
    rw [List.getD_append _ _ _ _ hm, List.getD_append _ _ _ _ (by simpa using h),
      List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
  · rw [List.getD_append_right _ _ _ _ (by simpa using h),
      List.getD_append_right _ _ _ _ (by simpa using h)]
    simp

/-- In the word of `ts ++ f`, the Łukasiewicz path stays above `-ts.length` up to time `n`
exactly when `n` is less than the number of vertices of `ts`: the path first reaches
`-ts.length` when the trees of `ts` end. -/
private theorem forall_neg_lt_lukasiewiczPath_degrees_append_iff (ts f : PlaneForest α) (n : ℕ) :
    (∀ l ≤ n, -(ts.length : ℤ) < (degrees (ts ++ f)).lukasiewiczPath l) ↔ n < size ts := by
  have htake : (ts ++ f).take ts.length = ts := List.take_left' rfl
  constructor
  · intro h
    by_contra hn
    have := lukasiewiczPath_degrees_size_take (ts ++ f) (i := ts.length) (by simp)
    rw [htake] at this
    have := h _ (not_lt.1 hn)
    omega
  · intro hn l hl
    exact neg_lt_lukasiewiczPath_degrees (ts ++ f) (i := ts.length) (by rw [htake]; omega)

end PlaneForest

/-- For the word `k :: w`, the index `j + 1` is at the minimum of the path over `[j + 1, n + 1]`
exactly when `j` is at the minimum of the path of `w` over `[j, n]`. -/
private theorem forall_lukasiewiczPath_cons_succ_le_iff (k : ℕ) (w : List ℕ) (j n : ℕ) :
    (∀ l ∈ Finset.Icc (j + 1) (n + 1),
        (k :: w).lukasiewiczPath (j + 1) ≤ (k :: w).lukasiewiczPath l) ↔
      ∀ l ∈ Finset.Icc j n, w.lukasiewiczPath j ≤ w.lukasiewiczPath l := by
  simp only [Finset.mem_Icc]
  constructor
  · intro h l hl
    have := h (l + 1) (by omega)
    simp only [List.lukasiewiczPath_cons_succ] at this
    omega
  · intro h l hl
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : l ≠ 0)
    have := h l (by omega)
    simp only [List.lukasiewiczPath_cons_succ]
    omega

/-- For the word `k :: w`, the index `0` is at the minimum of the path over `[0, n + 1]` exactly
when the path of `w` stays above `-k` up to time `n`. -/
private theorem forall_lukasiewiczPath_cons_zero_le_iff (k : ℕ) (w : List ℕ) (n : ℕ) :
    (∀ l ∈ Finset.Icc 0 (n + 1), (k :: w).lukasiewiczPath 0 ≤ (k :: w).lukasiewiczPath l) ↔
      ∀ l ≤ n, -(k : ℤ) < w.lukasiewiczPath l := by
  simp only [Finset.mem_Icc, List.lukasiewiczPath_zero]
  constructor
  · intro h l hl
    have := h (l + 1) (by omega)
    simp only [List.lukasiewiczPath_cons_succ] at this
    omega
  · intro h l hl
    rcases l with _ | l
    · simp
    · have := h l (by omega)
      simp only [List.lukasiewiczPath_cons_succ]
      omega

/-- Counting the indices at the minimum of the path of `k :: w` up to time `n + 1`: the indices
`j + 1` contribute the count for `w` up to time `n`, and the index `0` contributes one exactly
when the path of `w` stays above `-k` up to time `n`. -/
private theorem card_filter_lukasiewiczPath_cons_succ (k : ℕ) (w : List ℕ) (n : ℕ) :
    {j ∈ Finset.range (n + 1) | ∀ l ∈ Finset.Icc j (n + 1),
        (k :: w).lukasiewiczPath j ≤ (k :: w).lukasiewiczPath l}.card =
      {j ∈ Finset.range n | ∀ l ∈ Finset.Icc j n,
        w.lukasiewiczPath j ≤ w.lukasiewiczPath l}.card +
        if ∀ l ≤ n, -(k : ℤ) < w.lukasiewiczPath l then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦
      if_congr (forall_lukasiewiczPath_cons_succ_le_iff k w j n) rfl rfl
  · exact if_congr (forall_lukasiewiczPath_cons_zero_le_iff k w n) rfl rfl

namespace PlaneForest

/-- **The height function of a forest from its Łukasiewicz path** (Le Gall, Proposition 1.2):
for `n` less than the number of vertices of `f`, the depth `H_n` of the `n`-th vertex in
depth-first order is the number of `j < n` at which the path `W` of the word of `f` is at its
minimum over `[j, n]`. An index `j` in an earlier tree is not counted, since the path at the start
of the tree of the `n`-th vertex is strictly smaller than at `j`. -/
theorem heights_getD_eq (f : PlaneForest α) {n : ℕ} (hn : n < f.size) :
    (heights f).getD n 0 = {j ∈ Finset.range n | ∀ l ∈ Finset.Icc j n,
      (degrees f).lukasiewiczPath j ≤ (degrees f).lukasiewiczPath l}.card := by
  induction n generalizing f with
  | zero =>
    obtain _ | ⟨⟨a, ts⟩, f⟩ := f
    · simp at hn
    · simp
  | succ n ih =>
    obtain _ | ⟨⟨a, ts⟩, f⟩ := f
    · simp at hn
    · have hn' : n < size (ts ++ f) := by
        simp only [size_cons, PlaneTree.size_node] at hn
        simp only [size_def, List.map_append, List.sum_append] at hn ⊢
        omega
      rw [degrees_node_cons, card_filter_lukasiewiczPath_cons_succ, ← ih (ts ++ f) hn',
        getD_heights_node_cons_succ]
      simp only [forall_neg_lt_lukasiewiczPath_degrees_append_iff]

end PlaneForest

/-- **The height function of a tree from its Łukasiewicz path** (Le Gall, Proposition 1.2): for
`n < t.size`, the depth `H_n` of the `n`-th vertex in depth-first order is the number of `j < n`
at which the path `W` of the word of `t` is at its minimum over `[j, n]`. -/
theorem PlaneTree.heights_getD_eq (t : PlaneTree α) {n : ℕ} (hn : n < t.size) :
    t.heights.getD n 0 = {j ∈ Finset.range n | ∀ l ∈ Finset.Icc j n,
      t.degrees.lukasiewiczPath j ≤ t.degrees.lukasiewiczPath l}.card := by
  simpa using PlaneForest.heights_getD_eq [t] (by simpa using hn)

/-! ### Checks -/

section Checks

/-- The height function of `node [node [leaf], leaf]` is `[0, 1, 2, 1]`. -/
example : (PlaneTree.node () [.node () [.leaf ()], .leaf ()]).heights = [0, 1, 2, 1] := by
  simp [PlaneTree.leaf_def]

/-- The forest `[leaf, node [leaf]]` has the height function `[0, 0, 1]`, one zero per root. -/
example : PlaneForest.heights [PlaneTree.leaf (), .node () [.leaf ()]] = [0, 0, 1] := by
  simp [PlaneTree.leaf_def]

end Checks

end TauCeti
