/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.TakeWhile
import TauCeti.Data.List.Map
import TauCeti.Data.List.GetD

/-!
# The height function of plane trees and forests

The height function of a plane tree lists the depths of its vertices in depth-first order; that
of a plane forest lists those of its trees one after another, so that each root has depth `0`.
This file defines

* `TauCeti.PlaneTree.heights` and `TauCeti.PlaneForest.heights`, these lists of depths;
* `List.IsForestHeights`, the admissible height lists, and `List.toPlaneForestOfHeights`,
  their decoder to unlabelled plane forests.

They are the depths of the Ulam–Harris addresses `TauCeti.PlaneTree.vertices`
(`TauCeti.PlaneTree.heights_eq_map_length_vertices`), so the height of a tree is the largest
term of its height function (`TauCeti.PlaneTree.foldr_max_heights`) and the generation sizes
count its terms (`TauCeti.PlaneTree.count_heights`). A forest has a vertex of depth at least `h`
exactly when one of its trees has height at least `h`
(`TauCeti.PlaneForest.exists_mem_heights_le_iff`).

The main results express the height function through the Łukasiewicz path `W` of the
depth-first word of numbers of children (Le Gall, Proposition 1.2): for `n` below the number of
vertices, `H_n` is the number of indices `j < n` with `W_j = min_{j ≤ l ≤ n} W_l`. This is
`TauCeti.PlaneForest.heights_getD_eq` for forests and `TauCeti.PlaneTree.heights_getD_eq` for
trees. Through it, the height function of a forest of independent Bienaymé–Galton–Watson trees is
a functional of a random walk, the form in which its scaling limits are studied.

Conversely, admissible height lists code unique unlabelled forests
(`List.isForestHeights_iff_existsUnique`). The zeros separate the trees, and decoding splits
at each zero. Le Gall states without proof that one tree is determined by its height function
(p. 249), and that a sequence of trees is determined by its height process, the values between
the k-th zero and the next forming the height function of the k-th tree (§1.3, p. 254). The
admissibility criterion, the decoder and the proofs are supplied here. Concatenation is described by
`List.IsForestHeights.append` and `List.isForestHeights_add_iff`, the counterparts of
`List.IsForestCode.append` and `List.isForestCode_add_iff`.

## Implementation notes

The forest formula is proved by induction on `n`, removing the first root. For a forest whose
first tree is `node a ts`, the word is `ts.length` followed by the word of `ts ++ f`, and the
height function at `n + 1` is that of `ts ++ f` at `n`, raised by one exactly when `n` falls in
`ts`. On the path side, an index `j + 1` is counted for the word exactly when `j` is counted for
`ts ++ f`, and the index `0` is counted exactly when the path of `ts ++ f` stays above
`-ts.length` up to time `n`, that is, when `n` falls in `ts`.

The decoder is well-founded recursion on list length. For `h :: t`, it lowers and decodes the
nonzero prefix of `t` to obtain the first tree's children, and decodes the suffix from the next
zero to obtain the other trees. Within the block of a root, the vertices at depth one start the
subtrees of its children, each running until the next vertex at depth one; thus each vertex hangs
from the last earlier vertex one level up. Both inverse identities are then inductions on list
length or on trees and forests. The decoder interface follows `List.toPlaneForest` and
`TauCeti.PlaneForest.toPlaneForest_degrees` in
`TauCeti.Combinatorics.Tree.Plane.Lukasiewicz`; the
inverse arguments here instead split at zeros.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), 245–311,
  arXiv:math/0511515, §1.1, the characterization of one tree by its height function on p. 249,
  Proposition 1.2 on p. 250, and §1.3, the characterization of a sequence of trees by its height
  process on p. 254.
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

/-- Every term of the height function of a tree is at most the height of the tree; past the end the
terms are read as `0`. -/
theorem heights_getD_le_height (t : PlaneTree α) (k : ℕ) : t.heights.getD k 0 ≤ t.height := by
  rw [heights_eq_map_length_vertices]
  rcases List.getD_mem_or_eq_default (t.vertices.map List.length) k 0 with h | h
  · obtain ⟨u, hu, hk⟩ := List.mem_map.1 h
    exact hk ▸ length_le_height hu
  · rw [h]
    exact Nat.zero_le _

/-- The height of a tree is the largest term of its height function. -/
theorem foldr_max_heights (t : PlaneTree α) : t.heights.foldr max 0 = t.height := by
  rw [heights_eq_map_length_vertices, ← Nat.bot_eq_zero]
  refine le_antisymm (List.max_le_of_forall_le _ _ ?_) ?_
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun u hu ↦ length_le_height hu
  · obtain ⟨u, hu, hlen⟩ := exists_mem_vertices_length_eq_height t
    exact List.le_max_of_le (List.mem_map_of_mem hu) hlen.ge

/-- Some vertex of a tree has depth at least `h` exactly when the tree has height at least `h`. -/
theorem exists_mem_heights_le_iff {t : PlaneTree α} {h : ℕ} :
    (∃ k ∈ t.heights, h ≤ k) ↔ h ≤ t.height := by
  simp only [heights_eq_map_length_vertices, List.mem_map, exists_exists_and_eq_and]
  refine ⟨fun ⟨u, hu, hh⟩ ↦ hh.trans (length_le_height hu), fun hh ↦ ?_⟩
  obtain ⟨u, hu, hlen⟩ := exists_mem_vertices_length_eq_height t
  exact ⟨u, hu, hh.trans_eq hlen.symm⟩

end PlaneTree

namespace PlaneForest

/-- A forest has one term in its height function for each of its vertices. -/
@[simp] theorem length_heights (f : PlaneForest α) : (heights f).length = f.size := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

/-- Some vertex of a forest has depth at least `h` exactly when some tree of the forest has height
at least `h`. -/
theorem exists_mem_heights_le_iff {f : PlaneForest α} {h : ℕ} :
    (∃ k ∈ heights f, h ≤ k) ↔ ∃ t ∈ f, h ≤ t.height := by
  simp only [heights_eq_flatMap, List.mem_flatMap, ← PlaneTree.exists_mem_heights_le_iff]
  tauto

/-- Removing the first root: past the root of `node a ts`, the height function of
`node a ts :: f` is that of `ts ++ f`, raised by one inside the subtrees of the children `ts`. -/
private theorem getD_heights_node_cons_succ (a : α) (ts f : PlaneForest α) (n : ℕ) :
    (heights (.node a ts :: f)).getD (n + 1) 0 =
      (heights (ts ++ f)).getD n 0 + if n < size ts then 1 else 0 := by
  simp only [heights_cons, PlaneTree.heights_node, heights_append, List.cons_append,
    List.getD_cons_succ]
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]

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

/-- The heights read on a sequence of numbers of children, for the depth-first word of a forest,
are the terms of the height function of the forest. -/
theorem forestHeight_degrees (f : PlaneForest α) {n : ℕ} (hn : n < f.size) :
    forestHeight (fun j ↦ (degrees f).getD j 0) n = (heights f).getD n 0 := by
  rw [heights_getD_eq f hn, forestHeight_eq_card_filter_lukasiewiczPath
    (fun _ _ ↦ rfl) (by simpa using hn.le)]

/-- The term of index `n` of the height function of a forest is at most `n`; past the end the terms
are read as `0`. -/
theorem heights_getD_le (f : PlaneForest α) (n : ℕ) : (heights f).getD n 0 ≤ n := by
  rcases lt_or_ge n f.size with hn | hn
  · rw [← forestHeight_degrees f hn]
    exact forestHeight_le _ n
  · rw [List.getD_eq_default _ _ (by rwa [length_heights])]
    exact n.zero_le

end PlaneForest

/-- **The height function of a tree from its Łukasiewicz path** (Le Gall, Proposition 1.2): for
`n < t.size`, the depth `H_n` of the `n`-th vertex in depth-first order is the number of `j < n`
at which the path `W` of the word of `t` is at its minimum over `[j, n]`. -/
theorem PlaneTree.heights_getD_eq (t : PlaneTree α) {n : ℕ} (hn : n < t.size) :
    t.heights.getD n 0 = {j ∈ Finset.range n | ∀ l ∈ Finset.Icc j n,
      t.degrees.lukasiewiczPath j ≤ t.degrees.lukasiewiczPath l}.card := by
  simpa using PlaneForest.heights_getD_eq [t] (by simpa using hn)

/-- The heights read on a sequence of numbers of children, for the depth-first word of a tree, are
the terms of the height function of the tree. -/
theorem PlaneTree.forestHeight_degrees (t : PlaneTree α) {n : ℕ} (hn : n < t.size) :
    forestHeight (fun j ↦ t.degrees.getD j 0) n = t.heights.getD n 0 := by
  simpa using PlaneForest.forestHeight_degrees [t] (by simpa using hn)

/-- The term of index `n` of the height function of a tree is at most `n`; past the end the terms
are read as `0`. -/
theorem PlaneTree.heights_getD_le (t : PlaneTree α) (n : ℕ) : t.heights.getD n 0 ≤ n := by
  simpa using PlaneForest.heights_getD_le [t] n

/-- In a tree with at least two vertices, the second vertex in depth-first order is a child of the
root. -/
theorem PlaneTree.heights_getD_one {t : PlaneTree α} (ht : 1 < t.size) :
    t.heights.getD 1 0 = 1 := by
  obtain ⟨a, _ | ⟨⟨b, us⟩, f⟩⟩ := t
  · simp at ht
  · simp

/-! ### Coding by the height function -/

/-- A list is an admissible height function for a forest of `r` trees when it has `r` zeros,
starts at zero when nonempty, and rises by at most one at each step. -/
def _root_.List.IsForestHeights (H : List ℕ) (r : ℕ) : Prop :=
  H.count 0 = r ∧ H.head?.getD 0 = 0 ∧
    ∀ i : ℕ, i + 1 < H.length → H.getD (i + 1) 0 ≤ H.getD i 0 + 1

/-- Admissible height functions are characterized by their zero count, initial value and step
bounds. -/
theorem _root_.List.isForestHeights_iff {H : List ℕ} {r : ℕ} :
    H.IsForestHeights r ↔ H.count 0 = r ∧ H.head?.getD 0 = 0 ∧
      ∀ i : ℕ, i + 1 < H.length → H.getD (i + 1) 0 ≤ H.getD i 0 + 1 :=
  Iff.rfl

/-- The empty list is admissible exactly for a forest with no trees. -/
@[simp] theorem _root_.List.isForestHeights_nil_iff {r : ℕ} :
    ([] : List ℕ).IsForestHeights r ↔ r = 0 := by
  simp [List.isForestHeights_iff, eq_comm]

/-- The step condition in `List.IsForestHeights` is a chain condition. -/
theorem _root_.List.isForestHeights_iff_isChain {H : List ℕ} {r : ℕ} :
    H.IsForestHeights r ↔ H.count 0 = r ∧ H.head?.getD 0 = 0 ∧
      H.IsChain (fun a b ↦ b ≤ a + 1) := by
  rw [List.isForestHeights_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [List.isChain_iff_getElem]
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi)]

instance _root_.List.instDecidableIsForestHeights (H : List ℕ) (r : ℕ) :
    Decidable (H.IsForestHeights r) :=
  decidable_of_iff' _ List.isForestHeights_iff_isChain

namespace PlaneForest

/-- A forest's height function has one zero for each tree. -/
@[simp] theorem count_zero_heights (f : PlaneForest α) : (heights f).count 0 = f.length := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih, PlaneTree.count_heights]; omega

end PlaneForest

/-- Consecutive depths in a forest's depth-first order rise by at most one, including the drop
from one tree to the next root. -/
theorem PlaneForest.isChain_heights (f : PlaneForest α) :
    (PlaneForest.heights f).IsChain (fun a b ↦ b ≤ a + 1) := by
  rw [List.isChain_iff_getElem]
  intro k hk
  rw [← List.getD_eq_getElem _ _ hk, ← List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk),
    ← forestHeight_degrees f (by simpa using hk),
    ← forestHeight_degrees f (by simpa using Nat.lt_of_succ_lt hk)]
  exact forestHeight_succ_le _ k

/-- Consecutive depths in a tree's depth-first order rise by at most one. -/
theorem PlaneTree.isChain_heights (t : PlaneTree α) :
    t.heights.IsChain (fun a b ↦ b ≤ a + 1) := by
  simpa only [PlaneForest.heights_singleton] using PlaneForest.isChain_heights [t]

/-- The height function of a forest is admissible, with one zero for each tree. -/
theorem PlaneForest.isForestHeights_heights (f : PlaneForest α) :
    (heights f).IsForestHeights f.length := by
  rw [List.isForestHeights_iff_isChain]
  refine ⟨count_zero_heights f, ?_, PlaneForest.isChain_heights f⟩
  cases f <;> simp

/-- The height function of a tree is admissible for one tree. -/
theorem PlaneTree.isForestHeights_heights (t : PlaneTree α) : t.heights.IsForestHeights 1 := by
  simpa using PlaneForest.isForestHeights_heights [t]

namespace PlaneForest

/-- The unlabelled plane forest decoded from a height list by splitting at its zeros. On `h :: t`,
the first term `h` is taken as a root whatever its value (it is `0` on an admissible list), the
heights before the next zero are lowered by one, then decoded, to give its children, and the
remaining trees are decoded from the rest. It is a left inverse of `PlaneForest.heights`
(`PlaneForest.toPlaneForestOfHeights_heights`), and a right inverse on admissible lists
(`List.IsForestHeights.heights_toPlaneForestOfHeights`). -/
def _root_.List.toPlaneForestOfHeights : List ℕ → PlaneForest Unit
  | [] => []
  | _ :: t => .node () (List.toPlaneForestOfHeights ((t.takeWhile (· ≠ 0)).map (· - 1))) ::
      List.toPlaneForestOfHeights (t.dropWhile (· ≠ 0))
termination_by H => H.length
decreasing_by
  · simp only [List.length_map, List.length_cons]
    exact Nat.lt_of_le_of_lt ((List.takeWhile_sublist _).length_le) (Nat.lt_succ_self _)
  · simp only [List.length_cons]
    exact Nat.lt_of_le_of_lt (List.length_dropWhile_le _ _) (Nat.lt_succ_self _)

/-- The empty height list decodes to the empty forest. -/
@[simp] theorem _root_.List.toPlaneForestOfHeights_nil : List.toPlaneForestOfHeights [] = [] := by
  rw [List.toPlaneForestOfHeights]

/-- Decoding a nonempty height list splits its tail at the next zero. -/
@[simp] theorem _root_.List.toPlaneForestOfHeights_cons (h : ℕ) (t : List ℕ) :
    (h :: t).toPlaneForestOfHeights =
      .node () (((t.takeWhile (· ≠ 0)).map (· - 1)).toPlaneForestOfHeights) ::
        (t.dropWhile (· ≠ 0)).toPlaneForestOfHeights := by
  rw [List.toPlaneForestOfHeights]

mutual
/-- Decoding one tree followed by a list which is empty or starts at zero prepends that tree. -/
private theorem toPlaneForestOfHeights_tree_heights_append : ∀ (t : PlaneTree Unit) (H : List ℕ),
    H.takeWhile (· ≠ 0) = [] →
      (t.heights ++ H).toPlaneForestOfHeights = t :: H.toPlaneForestOfHeights
  | .node () ts, H, hH => by
    have hts : (heights ts).toPlaneForestOfHeights = ts := by
      simpa using toPlaneForestOfHeights_forest_heights_append ts [] (by simp)
    have hpos : ∀ a ∈ (heights ts).map (· + 1), decide (a ≠ 0) = true := by
      intro a ha
      simp only [decide_eq_true_eq]
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      omega
    have hdrop : H.dropWhile (· ≠ 0) = H := by
      simpa only [hH, List.nil_append] using
        (List.takeWhile_append_dropWhile (p := (· ≠ 0)) (l := H))
    simp only [decide_not] at hH hpos hdrop
    simp [List.takeWhile_append_of_pos hpos, List.dropWhile_append_of_pos hpos,
      hH, hdrop, hts, Function.comp_def]

/-- Decoding a forest followed by a list which is empty or starts at zero appends that forest. -/
private theorem toPlaneForestOfHeights_forest_heights_append :
    ∀ (f : PlaneForest Unit) (H : List ℕ),
    H.takeWhile (· ≠ 0) = [] →
      (heights f ++ H).toPlaneForestOfHeights = f ++ H.toPlaneForestOfHeights
  | [], H, _ => by simp
  | t :: f, H, hH => by
    have htail : (heights f ++ H).takeWhile (· ≠ 0) = [] := by
      obtain _ | ⟨s, f⟩ := f
      · simpa only [heights_nil, List.nil_append] using hH
      · obtain ⟨⟨⟩, ss⟩ := s
        rw [heights_cons, PlaneTree.heights_node, List.cons_append]
        exact List.takeWhile_cons_of_neg (by simp)
    rw [heights_cons, List.append_assoc,
      toPlaneForestOfHeights_tree_heights_append t (heights f ++ H) htail,
      toPlaneForestOfHeights_forest_heights_append f H hH, List.cons_append]
end

/-- Decoding the height function of an unlabelled forest gives the forest back. -/
@[simp] theorem toPlaneForestOfHeights_heights (f : PlaneForest Unit) :
    (heights f).toPlaneForestOfHeights = f := by
  simpa using toPlaneForestOfHeights_forest_heights_append f [] (by simp)

end PlaneForest

private theorem isForestHeights_takeWhile_map_sub_one (t : List ℕ)
    (hhead : t.head?.getD 0 ≤ 1) (hchain : t.IsChain (fun a b ↦ b ≤ a + 1)) :
    ((t.takeWhile (· ≠ 0)).map (· - 1)).IsForestHeights
      (((t.takeWhile (· ≠ 0)).map (· - 1)).count 0) := by
  have hchain_take : (t.takeWhile (· ≠ 0)).IsChain (fun a b ↦ b ≤ a + 1) :=
    hchain.prefix (List.takeWhile_prefix _)
  rw [List.isForestHeights_iff_isChain]
  refine ⟨rfl, ?_, List.isChain_map_of_isChain (· - 1) (fun _ _ h ↦ by omega) hchain_take⟩
  obtain _ | ⟨a, t⟩ := t
  · simp
  · by_cases ha : a = 0
    · simp [ha]
    · simp only [List.head?_cons, Option.getD_some] at hhead
      simp [ha, Nat.sub_eq_zero_of_le hhead]

private theorem isForestHeights_dropWhile (t : List ℕ)
    (hchain : t.IsChain (fun a b ↦ b ≤ a + 1)) :
    (t.dropWhile (· ≠ 0)).IsForestHeights ((t.dropWhile (· ≠ 0)).count 0) := by
  rw [List.isForestHeights_iff_isChain]
  refine ⟨rfl, ?_, hchain.suffix (List.dropWhile_suffix _)⟩
  cases hnil : t.dropWhile (· ≠ 0) with
  | nil => simp
  | cons a u =>
    have h := List.head?_dropWhile_not (· ≠ 0) t
    rw [hnil] at h
    simpa only [List.head?_cons, Option.getD_some, decide_eq_false_iff_not, not_not] using h

/-- Decoding an admissible height list gives a forest with that height function. -/
theorem _root_.List.IsForestHeights.heights_toPlaneForestOfHeights {H : List ℕ} {r : ℕ}
    (hH : H.IsForestHeights r) : PlaneForest.heights H.toPlaneForestOfHeights = H := by
  induction H using List.toPlaneForestOfHeights.induct generalizing r with
  | case1 => simp
  | case2 h t ihu ihv =>
    have hh : h = 0 := by
      simpa only [List.head?_cons, Option.getD_some] using (List.isForestHeights_iff.1 hH).2.1
    subst h
    have hchain : (0 :: t).IsChain (fun a b ↦ b ≤ a + 1) :=
      (List.isForestHeights_iff_isChain.1 hH).2.2
    have hhead : t.head?.getD 0 ≤ 1 := by
      obtain _ | ⟨a, t⟩ := t
      · simp
      · exact hchain.rel_head? (by simp)
    have hu := isForestHeights_takeWhile_map_sub_one t hhead hchain.tail
    have hv := isForestHeights_dropWhile t hchain.tail
    have huheights := ihu hu
    have hvheights := ihv hv
    have hsucc : ((t.takeWhile (· ≠ 0)).map (· - 1)).map (· + 1) = t.takeWhile (· ≠ 0) :=
      List.map_add_map_tsub fun _ ha ↦
        Nat.one_le_iff_ne_zero.2 (by simpa using List.mem_takeWhile_imp ha)
    simp only [decide_not] at huheights hvheights hsucc
    simp [huheights, hvheights, hsucc, List.takeWhile_append_dropWhile]

/-- Decoding an admissible height list for `r` gives a forest of `r` trees. -/
theorem _root_.List.IsForestHeights.length_toPlaneForestOfHeights {H : List ℕ} {r : ℕ}
    (h : H.IsForestHeights r) : H.toPlaneForestOfHeights.length = r :=
  (PlaneForest.count_zero_heights _).symm.trans
    ((congrArg (List.count 0) h.heights_toPlaneForestOfHeights).trans
      (List.isForestHeights_iff.1 h).1)

/-- An admissible height list for `r` followed by one for `s` is admissible for `r + s`. -/
theorem _root_.List.IsForestHeights.append {u v : List ℕ} {r s : ℕ}
    (hu : u.IsForestHeights r) (hv : v.IsForestHeights s) : (u ++ v).IsForestHeights (r + s) := by
  simpa [hu.length_toPlaneForestOfHeights, hv.length_toPlaneForestOfHeights,
    hu.heights_toPlaneForestOfHeights, hv.heights_toPlaneForestOfHeights] using
    PlaneForest.isForestHeights_heights (u.toPlaneForestOfHeights ++ v.toPlaneForestOfHeights)

/-- A height list is admissible for `r + s` exactly when it is an admissible height list for `r`
followed by an admissible height list for `s`. -/
theorem _root_.List.isForestHeights_add_iff {H : List ℕ} {r s : ℕ} :
    H.IsForestHeights (r + s) ↔ ∃ u v, H = u ++ v ∧ u.IsForestHeights r ∧ v.IsForestHeights s := by
  constructor
  · intro h
    have hlen := h.length_toPlaneForestOfHeights
    refine ⟨PlaneForest.heights (H.toPlaneForestOfHeights.take r),
      PlaneForest.heights (H.toPlaneForestOfHeights.drop r), ?_, ?_, ?_⟩
    · rw [← PlaneForest.heights_append, List.take_append_drop,
        h.heights_toPlaneForestOfHeights]
    · simpa [hlen] using
        PlaneForest.isForestHeights_heights (H.toPlaneForestOfHeights.take r)
    · simpa [hlen] using
        PlaneForest.isForestHeights_heights (H.toPlaneForestOfHeights.drop r)
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact hu.append hv

/-- The height function determines an unlabelled plane forest. -/
theorem PlaneForest.heights_injective : Function.Injective (heights : PlaneForest Unit → List ℕ) :=
  Function.LeftInverse.injective toPlaneForestOfHeights_heights

/-- **The coding of plane forests by the height function** (Le Gall, pp. 249 and 254). A list
is admissible for `r` exactly when it is the height function of a unique unlabelled plane forest of
`r` trees. -/
theorem _root_.List.isForestHeights_iff_existsUnique {H : List ℕ} {r : ℕ} :
    H.IsForestHeights r ↔
      ∃! f : PlaneForest Unit, f.length = r ∧ PlaneForest.heights f = H := by
  constructor
  · intro h
    refine ⟨H.toPlaneForestOfHeights, ⟨h.length_toPlaneForestOfHeights,
      h.heights_toPlaneForestOfHeights⟩, ?_⟩
    rintro f ⟨-, rfl⟩
    exact (PlaneForest.toPlaneForestOfHeights_heights f).symm
  · rintro ⟨f, ⟨rfl, rfl⟩, -⟩
    exact f.isForestHeights_heights

/-- The height function determines an unlabelled plane tree. -/
theorem PlaneTree.heights_injective : Function.Injective (heights : PlaneTree Unit → List ℕ) := by
  intro s t h
  have h' : PlaneForest.heights [s] = PlaneForest.heights [t] := by
    simpa only [PlaneForest.heights_singleton] using h
  exact (List.cons.inj (PlaneForest.heights_injective h')).1

/-- The height lists of unlabelled plane trees are exactly the admissible lists for one tree. -/
theorem PlaneTree.range_heights :
    Set.range (heights : PlaneTree Unit → List ℕ) = {H | H.IsForestHeights 1} := by
  ext H
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    simpa only [Set.mem_ofPred_eq] using t.isForestHeights_heights
  · obtain ⟨f, ⟨hf, rfl⟩, -⟩ := List.isForestHeights_iff_existsUnique.1 h
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hf
    exact ⟨t, (PlaneForest.heights_singleton t).symm⟩

/-! ### Checks -/

section Checks

/-- The height function of `node [node [leaf], leaf]` is `[0, 1, 2, 1]`. -/
example : (PlaneTree.node () [.node () [.leaf ()], .leaf ()]).heights = [0, 1, 2, 1] := by
  simp [PlaneTree.leaf_def]

/-- The forest `[leaf, node [leaf]]` has the height function `[0, 0, 1]`, one zero per root. -/
example : PlaneForest.heights [PlaneTree.leaf (), .node () [.leaf ()]] = [0, 0, 1] := by
  simp [PlaneTree.leaf_def]

/-- `[0, 1, 2, 1]` is admissible for one tree. -/
example : ([0, 1, 2, 1] : List ℕ).IsForestHeights 1 := by decide

/-- Decoding `[0, 1, 2, 1]` makes its last vertex a child of the root. -/
example : List.toPlaneForestOfHeights [0, 1, 2, 1] =
    [PlaneTree.node () [.node () [.leaf ()], .leaf ()]] := by simp [PlaneTree.leaf_def]

/-- `[0, 2]` is inadmissible because its rise is two. -/
example (r : ℕ) : ¬([0, 2] : List ℕ).IsForestHeights r := by
  rw [List.isForestHeights_iff]
  rintro ⟨-, -, h⟩
  simpa using h 0 (by decide)

/-- `[1, 2]` is inadmissible because it does not start at zero. -/
example (r : ℕ) : ¬([1, 2] : List ℕ).IsForestHeights r := by
  rw [List.isForestHeights_iff]
  rintro ⟨-, h, -⟩
  simp at h

/-- `[0, 0, 1]` decodes to the forest `[leaf, node [leaf]]`. -/
example : List.toPlaneForestOfHeights [0, 0, 1] =
    [PlaneTree.leaf (), PlaneTree.node () [.leaf ()]] := by simp [PlaneTree.leaf_def]

/-- In `[0, 1, 2, 1, 2]`, the last vertex hangs from the last earlier vertex at depth one. -/
example : List.toPlaneForestOfHeights [0, 1, 2, 1, 2] =
      [PlaneTree.node () [.node () [.leaf ()], .node () [.leaf ()]]] ∧
    List.toPlaneForestOfHeights [0, 1, 2, 1, 2] ≠
      [PlaneTree.node () [.node () [.leaf (), .leaf ()], .leaf ()]] := by
  simp [PlaneTree.leaf_def]

/-- Attaching that vertex to the first depth-one vertex instead gives heights `[0, 1, 2, 2, 1]`. -/
example : (PlaneTree.node () [.node () [.leaf (), .leaf ()], .leaf ()]).heights =
    [0, 1, 2, 2, 1] := by simp [PlaneTree.leaf_def]

end Checks

end TauCeti
