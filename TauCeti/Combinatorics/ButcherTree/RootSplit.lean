/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.BushyTall
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Root splits of rooted trees

A random rooted tree can be indexed by its number of vertices or by its number of leaves. The
*root split* of a tree in either convention is the multiset of the sizes of the subtrees at its
root, retaining repeated sizes. A Markov branching law is specified by the distribution of the
root split at each size, so this file records which multisets can occur.

Write `A` for a set of admissible sizes. A multiset `s` is an allowed split of the size `n` when
its parts lie in `A` and

* in the vertex convention, `1 + ∑_{i ∈ s} i = n`, the root itself being counted;
* in the leaf convention, `∑_{i ∈ s} i = n`, or `n = 1` and `s` is empty, for a single vertex.

In the leaf convention a single child of the same size `n` is allowed: a unary root does not
change the number of leaves. When the admissible sizes are positive, every part of an allowed
split other than this split `(n)` is smaller than `n`. In the vertex convention every part is
smaller than `n`, whatever the admissible sizes.

Away from the terminal split of a single leaf, the root split is a partition of the size, less the
root in the vertex convention. Multisets of positive integers with a given sum are identified with
`Nat.Partition` by `Nat.Partition.partsEquiv`. Counts of a split, the multiplicities `m_j`,
are `Multiset.count`: they determine the split by `Multiset.ext`, add up to its cardinality
by `Multiset.toFinset_sum_count_eq`, and `∑_j j m_j = ∑_{i ∈ s} i` is
`Finset.sum_multiset_count`.

## Main declarations

* `TauCeti.ButcherTree.Size`: the vertex and the leaf conventions.
* `TauCeti.ButcherTree.size b t`: the order or the leaf count of `t`.
* `TauCeti.ButcherTree.rootSplit b t`: the multiset of the sizes of the children of the root.
* `TauCeti.ButcherTree.Allowed b A n s`: `s` is an allowed split of the size `n` with parts in `A`.
* `TauCeti.ButcherTree.unary t`: the tree `[t]` with a new root above `t`, whose root split is the
  single part `(size b t)`.

## Main results

* `TauCeti.ButcherTree.range_size`: every positive size is attained in both conventions.
* `TauCeti.ButcherTree.allowed_rootSplit`: the root split of a tree is an allowed split of its
  size, with all positive integers admissible.
* `TauCeti.ButcherTree.exists_parts_eq_rootSplit`: away from the terminal split of a single leaf,
  the root split is a partition of the size of the tree, less one in the vertex convention. For a
  fixed convention, `TauCeti.ButcherTree.exists_parts_eq_rootSplit_vertices` and
  `TauCeti.ButcherTree.exists_parts_eq_rootSplit_leaves` give partitions of `t.order - 1` and of
  `t.leafCount`.
* `TauCeti.ButcherTree.size_node_of_allowed`: grafting trees whose sizes form an allowed split of
  a positive size `n` gives a tree of size `n`, with that root split by
  `TauCeti.ButcherTree.rootSplit_node`.
* `TauCeti.ButcherTree.exists_rootSplit_eq_iff`: the pairs of a size and a root split that occur
  are exactly the positive sizes with their allowed splits.
* `TauCeti.ButcherTree.Allowed.lt_of_mem`, `TauCeti.ButcherTree.Allowed.lt_of_mem_of_ne_singleton`:
  the parts of an allowed split are smaller than the size, except in the leaf split `(n)`; in the
  leaf convention this needs positive admissible sizes.
* `TauCeti.ButcherTree.order_unary`, `TauCeti.ButcherTree.leafCount_unary`: a unary root adds a
  vertex and keeps the number of leaves.

## References

* [HM] B. Haas and G. Miermont, [*Scaling limits of Markov branching trees with applications to
  Galton-Watson and random unordered trees*](https://arxiv.org/pdf/1003.3632v3),
  arXiv:1003.3632v3, §1.2.
-/

public section

namespace TauCeti.ButcherTree

/-- The two conventions for the size of a rooted tree. -/
inductive Size : Type
  /-- The size is the number of vertices, including the root. -/
  | vertices
  /-- The size is the number of leaves. -/
  | leaves
  deriving DecidableEq

/-- The size of a rooted tree: its order in the vertex convention and its leaf count in the leaf
convention. -/
noncomputable def size : Size → ButcherTree → ℕ
  | .vertices => order
  | .leaves => leafCount

/-- In the vertex convention the size is the order. -/
@[simp] theorem size_vertices : size .vertices = order := (rfl)

/-- In the leaf convention the size is the leaf count. -/
@[simp] theorem size_leaves : size .leaves = leafCount := (rfl)

/-- Every rooted tree has positive size. -/
theorem one_le_size (b : Size) (t : ButcherTree) : 1 ≤ size b t := by
  cases b
  · simpa only [size_vertices] using t.one_le_order
  · simpa only [size_leaves] using t.one_le_leafCount

/-- The sizes of rooted trees are exactly the positive integers, in both conventions. -/
@[simp] theorem range_size (b : Size) : Set.range (size b) = Set.Ioi 0 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (one_le_size b)) fun n (hn : 0 < n) ↦ ?_
  cases b
  · exact ⟨bushy (n - 1), by simp; omega⟩
  · exact ⟨bushy n, by simp [hn.ne']⟩

/-- The root split of a rooted tree: the multiset of the sizes of the children of its root. -/
noncomputable def rootSplit (b : Size) (t : ButcherTree) : Multiset ℕ := t.children.map (size b)

/-- The root split of `t` is the multiset of the sizes of the children of the root of `t`. -/
theorem rootSplit_def (b : Size) (t : ButcherTree) : rootSplit b t = t.children.map (size b) :=
  (rfl)

/-- The root split of `[t₁, …, t_m]` is the multiset of the sizes of `t₁, …, t_m`. -/
@[simp] theorem rootSplit_node (b : Size) (s : Multiset ButcherTree) :
    rootSplit b (node s) = s.map (size b) := by
  rw [rootSplit_def, children_node]

/-- The root split has one part for each child of the root. -/
@[simp] theorem card_rootSplit (b : Size) (t : ButcherTree) :
    (rootSplit b t).card = t.children.card := by
  rw [rootSplit_def, Multiset.card_map]

/-- The root split is empty exactly for the single vertex. -/
@[simp] theorem rootSplit_eq_zero_iff {b : Size} {t : ButcherTree} :
    rootSplit b t = 0 ↔ t = node 0 := by
  rw [rootSplit_def, Multiset.map_eq_zero, ← node_inj, node_children]

/-- A multiset `s` is an allowed split of the size `n` with admissible sizes `A` when its parts
lie in `A`, and either `1 + ∑_{i ∈ s} i = n` in the vertex convention, or in the leaf convention
`∑_{i ∈ s} i = n` or the terminal split `n = 1`, `s = 0` of a single leaf. -/
def Allowed (b : Size) (A : Set ℕ) (n : ℕ) (s : Multiset ℕ) : Prop :=
  (∀ i ∈ s, i ∈ A) ∧
    match b with
    | .vertices => s.sum + 1 = n
    | .leaves => s.sum = n ∨ (n = 1 ∧ s = 0)

variable {A : Set ℕ} {n : ℕ} {s : Multiset ℕ}

/-- An allowed split in the vertex convention adds up to the size less the root. -/
@[simp] theorem allowed_vertices_iff :
    Allowed .vertices A n s ↔ (∀ i ∈ s, i ∈ A) ∧ s.sum + 1 = n := Iff.rfl

/-- An allowed split in the leaf convention adds up to the size, or is the terminal split of a
single leaf. -/
@[simp] theorem allowed_leaves_iff :
    Allowed .leaves A n s ↔ (∀ i ∈ s, i ∈ A) ∧ (s.sum = n ∨ (n = 1 ∧ s = 0)) := Iff.rfl

/-- The parts of an allowed split are admissible sizes. -/
theorem Allowed.mem {b : Size} {i : ℕ} (h : Allowed b A n s) (hi : i ∈ s) : i ∈ A :=
  h.1 i hi

/-- With positive admissible sizes, a single vertex only has the empty split. -/
theorem allowed_vertices_one_iff (hA : A ⊆ Set.Ioi 0) : Allowed .vertices A 1 s ↔ s = 0 := by
  rw [allowed_vertices_iff]
  refine ⟨fun ⟨hpos, hsum⟩ ↦ ?_, by rintro rfl; simp⟩
  exact Nat.Partition.partition_zero_parts ⟨s, fun hi ↦ hA (hpos _ hi), by simpa using hsum⟩

/-- With positive admissible sizes including `1`, a single leaf either stops or has a single
child with one leaf. -/
theorem allowed_leaves_one_iff (hA : A ⊆ Set.Ioi 0) (h1 : 1 ∈ A) :
    Allowed .leaves A 1 s ↔ s = 0 ∨ s = {1} := by
  rw [allowed_leaves_iff]
  refine ⟨fun ⟨hpos, h⟩ ↦ ?_, ?_⟩
  · rcases h with hsum | ⟨-, rfl⟩
    · exact Or.inr (Nat.Partition.partition_one_parts ⟨s, fun hi ↦ hA (hpos _ hi), hsum⟩)
    · exact Or.inl rfl
  · rintro (rfl | rfl) <;> simp [h1]

/-- In the vertex convention every part of an allowed split is smaller than the size. -/
theorem Allowed.lt_of_mem {i : ℕ} (h : Allowed .vertices A n s) (hi : i ∈ s) : i < n := by
  have := Multiset.le_sum_of_mem hi
  have := (allowed_vertices_iff.mp h).2
  omega

/-- With positive admissible sizes, every part of an allowed split is smaller than the size,
unless the split is the single part `(n)`. That split is only allowed in the leaf convention, and in
the vertex convention `TauCeti.ButcherTree.Allowed.lt_of_mem` needs no assumption. -/
theorem Allowed.lt_of_mem_of_ne_singleton {b : Size} {i : ℕ} (h : Allowed b A n s)
    (hA : A ⊆ Set.Ioi 0) (hi : i ∈ s) (hs : s ≠ {n}) : i < n := by
  cases b
  · exact h.lt_of_mem hi
  obtain ⟨hpos, hsum | ⟨-, rfl⟩⟩ := allowed_leaves_iff.mp h
  · subst hsum
    exact Nat.Partition.lt_of_mem_parts (μ := ⟨s, fun hj ↦ hA (hpos _ hj), rfl⟩) hs hi
  · simp at hi

/-- The root split of a rooted tree is an allowed split of its size, with all positive integers
admissible. -/
theorem allowed_rootSplit (b : Size) (t : ButcherTree) :
    Allowed b (Set.Ioi 0) (size b t) (rootSplit b t) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = node s := ⟨_, (node_children t).symm⟩
  have hpos : ∀ i ∈ rootSplit b (node s), i ∈ Set.Ioi 0 := by
    simp only [rootSplit_node, Multiset.forall_mem_map_iff, Set.mem_Ioi]
    exact fun u _ ↦ one_le_size b u
  cases b
  · exact allowed_vertices_iff.mpr ⟨hpos, by simp [add_comm]⟩
  · exact allowed_leaves_iff.mpr ⟨hpos, by by_cases hs : s = 0 <;> simp [hs]⟩

/-- In the vertex convention, the root split of a rooted tree is a partition of its order less the
root. -/
theorem exists_parts_eq_rootSplit_vertices (t : ButcherTree) :
    ∃ μ : (t.order - 1).Partition, μ.parts = rootSplit .vertices t := by
  obtain ⟨hpos, hsum⟩ := allowed_vertices_iff.mp (allowed_rootSplit .vertices t)
  exact ⟨⟨rootSplit .vertices t, fun hi ↦ hpos _ hi, by simp only [size_vertices] at hsum; omega⟩,
    rfl⟩

/-- In the leaf convention, the root split of a rooted tree other than a single leaf is a partition
of its leaf count. -/
theorem exists_parts_eq_rootSplit_leaves {t : ButcherTree} (ht : t ≠ node 0) :
    ∃ μ : t.leafCount.Partition, μ.parts = rootSplit .leaves t := by
  obtain ⟨hpos, hsum | ⟨-, h0⟩⟩ := allowed_leaves_iff.mp (allowed_rootSplit .leaves t)
  · exact ⟨⟨rootSplit .leaves t, fun hi ↦ hpos _ hi, by simpa only [size_leaves] using hsum⟩,
      rfl⟩
  · exact absurd (rootSplit_eq_zero_iff.mp h0) ht

/-- Away from the terminal split of a single leaf, the root split of a rooted tree is a partition
of its size, less the root in the vertex convention. For a fixed convention,
`TauCeti.ButcherTree.exists_parts_eq_rootSplit_vertices` and
`TauCeti.ButcherTree.exists_parts_eq_rootSplit_leaves` state this without the `if`. -/
theorem exists_parts_eq_rootSplit (b : Size) (t : ButcherTree) (h : b = .leaves → t ≠ node 0) :
    ∃ μ : Nat.Partition (size b t - if b = .vertices then 1 else 0), μ.parts = rootSplit b t := by
  cases b
  · rw [size_vertices, ite_eq_left rfl]
    exact exists_parts_eq_rootSplit_vertices t
  · rw [size_leaves, ite_eq_right (by decide : Size.leaves ≠ .vertices), Nat.sub_zero]
    exact exists_parts_eq_rootSplit_leaves (h rfl)

/-- Grafting trees whose sizes form an allowed split of a positive size `n` gives a tree of size
`n`. Its root split is that allowed split by `TauCeti.ButcherTree.rootSplit_node`. -/
theorem size_node_of_allowed {b : Size} {s : Multiset ButcherTree}
    (h : Allowed b A n (s.map (size b))) (hn : 0 < n) : size b (node s) = n := by
  cases b
  · obtain ⟨-, hsum⟩ := allowed_vertices_iff.mp h
    simp only [size_vertices, order_node] at hsum ⊢
    rw [← hsum, add_comm]
  · obtain ⟨-, hsum | ⟨rfl, hs⟩⟩ := allowed_leaves_iff.mp h
    · have hs : s ≠ 0 := by
        rintro rfl
        simp at hsum
        omega
      simpa [hs] using hsum
    · simp [Multiset.map_eq_zero.mp hs]

/-- The pairs of a size and a root split that occur for rooted trees are exactly the positive
sizes `n` with their allowed splits, all positive integers being admissible. -/
theorem exists_rootSplit_eq_iff {b : Size} :
    (∃ t, size b t = n ∧ rootSplit b t = s) ↔ 0 < n ∧ Allowed b (Set.Ioi 0) n s := by
  refine ⟨?_, fun ⟨hn, h⟩ ↦ ?_⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨one_le_size b t, allowed_rootSplit b t⟩
  -- Graft, for each part `i`, a tree of size `i`.
  have : CanLift ℕ ButcherTree (size b) (· ∈ Set.Ioi 0) :=
    ⟨fun i hi ↦ Set.mem_range.mp (by rwa [range_size])⟩
  lift s to Multiset ButcherTree using h.1 with s'
  exact ⟨node s', size_node_of_allowed h hn, rootSplit_node _ _⟩

/-! ### The unary root -/

/-- The rooted tree `[t]` obtained from `t` by adding a new root whose single child is the root of
`t`. -/
noncomputable def unary (t : ButcherTree) : ButcherTree := node {t}

/-- The unary root over `t` is the graft `[t]` of the single tree `t`. -/
theorem unary_def (t : ButcherTree) : unary t = node {t} := (rfl)

/-- The unary root over `t` has the single child `t`. -/
@[simp] theorem children_unary (t : ButcherTree) : (unary t).children = {t} := by
  rw [unary_def, children_node]

/-- Adding a unary root is injective. -/
theorem unary_injective : Function.Injective unary := fun t u h ↦ by
  simpa using congrArg children h

/-- Two unary roots are equal exactly when the trees below them are. -/
@[simp] theorem unary_inj {t u : ButcherTree} : unary t = unary u ↔ t = u :=
  unary_injective.eq_iff

/-- A unary root adds one vertex. -/
@[simp] theorem order_unary (t : ButcherTree) : (unary t).order = t.order + 1 := by
  simp [unary_def, add_comm]

/-- Adding `k` unary roots adds `k` vertices. -/
@[simp] theorem order_iterate_unary (k : ℕ) (t : ButcherTree) :
    (unary^[k] t).order = t.order + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', order_unary, ih, add_assoc]

/-- A unary root does not change the number of leaves. -/
@[simp] theorem leafCount_unary (t : ButcherTree) : (unary t).leafCount = t.leafCount := by
  simp [unary_def]

/-- Adding unary roots does not change the number of leaves. -/
@[simp] theorem leafCount_iterate_unary (k : ℕ) (t : ButcherTree) :
    (unary^[k] t).leafCount = t.leafCount := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', leafCount_unary, ih]

/-- The root split of the unary root over `t` is the single part `(size b t)`. -/
@[simp] theorem rootSplit_unary (b : Size) (t : ButcherTree) :
    rootSplit b (unary t) = {size b t} := by
  simp [unary_def]

/-! ### Examples

A unary root over the cherry `bushy 2` has root split `(3)` in the vertex convention and `(2)` in
the leaf convention, where it keeps the size of the parent. -/

example : rootSplit .vertices (node {bushy 2}) = {3} := by simp

example : rootSplit .leaves (node {bushy 2}) = {2} := by simp

example : size .leaves (node {bushy 2}) = 2 := by simp

end TauCeti.ButcherTree
