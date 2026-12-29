/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent
public import TauCeti.Data.Tree.Subtrees
import Mathlib.Data.Set.Monotone
import TauCeti.Combinatorics.Enumerative.ListStatistics
import TauCeti.Data.List.InductionOnMin

/-!
# Min-max trees

A word `l` over a linearly ordered type has a *min-max tree* `M(l)`, a binary tree whose vertices
are the letters of `l`: if `m` is the first letter of `l` that is a least or a greatest letter of
`l`, and `l = u ++ m :: v` with `m` at this position, then the root of `M(l)` is `m` and its
subtrees are `M(u)` and `M(v)`. Reading the labels of `M(l)` in symmetric order gives back `l`.

In contrast to the increasing binary tree of a word, the definition is symmetric under reversing the
order of the letters, and the shapes which occur are restricted: every vertex with a left child has
a right child too. For a word with distinct letters, exactly one of the two steps next to the letter
of such a vertex is a descent. In Stanley's book the min-max trees of permutations are the tool for
computing the `cd`-index of the symmetric group.

## Main definitions

* `List.minMaxTree l`: the min-max tree `M(l)` of the word `l`.

## Main results

* `List.minMaxTree_append_cons`: the recursion for `M(l)`.
* `List.inorder_minMaxTree`: the symmetric order of `M(l)` is `l`.
* `List.minMaxTree_map`: relabeling the letters along a map that is strictly increasing or strictly
  decreasing on the letters of the word relabels the tree.
* `List.minMaxTree_inorder_of_mem_inorderSubtrees`: the subtrees of a min-max tree are min-max
  trees.
* `List.minMaxTree_map_perm_of_node_mem_inorderSubtrees`: moving a vertex of the tree of a word with
  distinct letters to a least or greatest place among the letters of its right subtree, and keeping
  or reversing the order of the latter, relabels the tree.
* `List.forall_lt_and_le_or_forall_gt_and_ge_of_node_mem_inorderSubtrees_minMaxTree`: every vertex
  is the first least or the first greatest letter of the subtree rooted at it.
* `List.left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil`: in `M(l)` a vertex without a
  right child has no left child.
* `List.sub_one_mem_descentSet_get_iff_of_left_getElem_inorderSubtrees_ne_nil`,
  `Function.Injective.sub_one_mem_descentSet_iff_of_left_getElem_inorderSubtrees_ne_nil`: if the
  vertex of `M(l)` at the position `i` has two children, then exactly one of `i - 1` and `i` is a
  descent. The first is for lists and requires the letters at `i` and `i + 1` to be different, the
  second is for injective functions, such as permutations.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, pp. 57–59.
* The definition and the statements follow `minMaxTree`, `minMaxTree_eq_node`,
  `symmOrder_minMaxTree`, `minMaxTree_eq_nil_iff`, `minMaxTree_map_of_strictMonoOn`,
  `minMaxTree_map_of_shift` and `exists_block` in
  `EnumerativeCombinatorics/Permutation/CDIndex/MinMaxTree.lean`, and
  `exists_min_max_mem_of_forall_not_isExtremeIn`, `ne_nil_of_ne_nil_of_isExtremeIn` and
  `xor_mem_descentSet` in `EnumerativeCombinatorics/Permutation/CDIndex/PsiOperator.lean`, of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There the letters are distinct natural numbers and the
  last statement is for permutations; here repeated letters are allowed where they make sense, and
  the proofs are inductions on the word.
-/

public section

open TauCeti

namespace List

open BinaryTree

variable {α β : Type*} [LinearOrder α]

/-- The **min-max tree** `M(l)` of a word `l`: it is empty if `l` is, and if `m` is the first letter
of `l` that is a least or a greatest letter of `l`, and `l = u ++ m :: v` with `m` at this position,
then `M(l)` has the root `m` with left subtree `M(u)` and right subtree `M(v)`. -/
def minMaxTree (l : List α) : BinaryTree α :=
  let i := l.findIdx fun x ↦ (∀ y ∈ l, x ≤ y) ∨ ∀ y ∈ l, y ≤ x
  if h : i < l.length then node l[i] (l.take i).minMaxTree (l.drop (i + 1)).minMaxTree else .nil
termination_by l.length
decreasing_by
  · rw [length_take]
    omega
  · rw [length_drop]
    omega

@[simp]
theorem minMaxTree_nil : ([] : List α).minMaxTree = .nil := by
  rw [minMaxTree]
  simp

/-- The recursion for `M(l)`: if `m` is a least or a greatest letter of `m :: v` and every
letter of `u` lies strictly between two letters of `m :: v`, then `M(u ++ m :: v)` has the root `m`
and the subtrees `M(u)` and `M(v)`. -/
theorem minMaxTree_append_cons {u v : List α} {m : α}
    (hm : (∀ x ∈ v, m ≤ x) ∨ ∀ x ∈ v, x ≤ m)
    (hu : ∀ x ∈ u, (∃ y ∈ m :: v, y < x) ∧ ∃ y ∈ m :: v, x < y) :
    (u ++ m :: v).minMaxTree = node m u.minMaxTree v.minMaxTree := by
  have hu' : ∀ x ∈ u, ¬((∀ y ∈ u ++ m :: v, x ≤ y) ∨ ∀ y ∈ u ++ m :: v, y ≤ x) := by
    intro x hx h
    obtain ⟨⟨y, hy, hyx⟩, z, hz, hxz⟩ := hu x hx
    exact h.elim (fun h ↦ (h y (mem_append_right _ hy)).not_gt hyx)
      fun h ↦ (h z (mem_append_right _ hz)).not_gt hxz
  have hidx : (u ++ m :: v).findIdx (fun x ↦ (∀ y ∈ u ++ m :: v, x ≤ y) ∨
      ∀ y ∈ u ++ m :: v, y ≤ x) = u.length := by
    rw [findIdx_append, findIdx_eq_length_of_false (by simpa only [decide_eq_false_iff_not]),
      findIdx_cons]
    grind
  rw [minMaxTree]
  simp only [hidx]
  simp

/-- If the first letter `m` of a word is a least or a greatest letter, then the root `m` of its
min-max tree has no left child, and its right subtree is the tree of the rest of the word. -/
theorem minMaxTree_cons {m : α} {v : List α} (hm : (∀ x ∈ v, m ≤ x) ∨ ∀ x ∈ v, x ≤ m) :
    (m :: v).minMaxTree = node m .nil v.minMaxTree := by
  simpa using minMaxTree_append_cons (u := []) hm (by simp)

@[simp]
theorem minMaxTree_singleton (a : α) : [a].minMaxTree = node a .nil .nil := by
  simpa using minMaxTree_cons (v := []) (by simp)

/-- The symmetric order of `M(l)` is `l`. -/
@[simp]
theorem inorder_minMaxTree (l : List α) : l.minMaxTree.inorder = l := by
  induction l using induction_on_min_max with
  | nil => simp
  | append_cons u m v hm hu ihu ihv => rw [minMaxTree_append_cons hm hu, inorder_node, ihu, ihv]

/-- A word is determined by its min-max tree. -/
theorem minMaxTree_injective : Function.Injective (minMaxTree (α := α)) :=
  Function.LeftInverse.injective inorder_minMaxTree

@[simp]
theorem minMaxTree_inj {l l' : List α} : l.minMaxTree = l'.minMaxTree ↔ l = l' :=
  minMaxTree_injective.eq_iff

@[simp]
theorem minMaxTree_eq_nil_iff {l : List α} : l.minMaxTree = .nil ↔ l = [] := by
  rw [← inorder_eq_nil_iff, inorder_minMaxTree]

/-- `M(l)` has as many vertices as `l` has letters. -/
@[simp]
theorem numNodes_minMaxTree (l : List α) : l.minMaxTree.numNodes = l.length := by
  rw [← length_inorder, inorder_minMaxTree]

/-- Relabeling the letters of a word along a map that is strictly increasing or strictly decreasing
on them relabels the min-max tree. -/
theorem minMaxTree_map [LinearOrder β] {f : α → β} {l : List α}
    (hf : StrictMonoOn f {x | x ∈ l} ∨ StrictAntiOn f {x | x ∈ l}) :
    (l.map f).minMaxTree = l.minMaxTree.map f := by
  induction l using induction_on_min_max with
  | nil => simp [BinaryTree.map]
  | append_cons u m v hm hu ihu ihv =>
    have hu' : {x | x ∈ u} ⊆ {x | x ∈ u ++ m :: v} := fun x hx ↦ mem_append_left _ hx
    have hv' : {x | x ∈ v} ⊆ {x | x ∈ u ++ m :: v} := fun x hx ↦
      mem_append_right _ (mem_cons_of_mem _ hx)
    rw [minMaxTree_append_cons hm hu, BinaryTree.map,
      ← ihu (hf.imp (StrictMonoOn.mono · hu') (StrictAntiOn.mono · hu')),
      ← ihv (hf.imp (StrictMonoOn.mono · hv') (StrictAntiOn.mono · hv')), map_append, map_cons]
    apply minMaxTree_append_cons <;>
      simp only [forall_mem_map]
    · obtain hf | hf := hf
      · exact hm.imp (fun h x hx ↦ (hf.le_iff_le (by simp) (by grind)).2 (h x hx))
          fun h x hx ↦ (hf.le_iff_le (by grind) (by simp)).2 (h x hx)
      · exact hm.symm.imp (fun h x hx ↦ (hf.le_iff_ge (by simp) (by grind)).2 (h x hx))
          fun h x hx ↦ (hf.le_iff_ge (by grind) (by simp)).2 (h x hx)
    · intro x hx
      obtain ⟨⟨y, hy, hyx⟩, z, hz, hxz⟩ := hu x hx
      have hy' := mem_append_right u hy
      have hz' := mem_append_right u hz
      obtain hf | hf := hf
      · exact ⟨⟨f y, mem_map_of_mem hy, hf hy' (hu' hx) hyx⟩,
          f z, mem_map_of_mem hz, hf (hu' hx) hz' hxz⟩
      · exact ⟨⟨f z, mem_map_of_mem hz, hf (hu' hx) hz' hxz⟩,
          f y, mem_map_of_mem hy, hf hy' (hu' hx) hyx⟩

/-- The subtrees rooted at the vertices of a min-max tree are the min-max trees of their labels. -/
theorem minMaxTree_inorder_of_mem_inorderSubtrees {l : List α} {s : BinaryTree α}
    (hs : s ∈ l.minMaxTree.inorderSubtrees) : s.inorder.minMaxTree = s := by
  induction l using induction_on_min_max with
  | nil => simp at hs
  | append_cons u m v hm hu ihu ihv =>
    rw [minMaxTree_append_cons hm hu, inorderSubtrees_node, mem_append, mem_cons] at hs
    obtain hs | rfl | hs := hs
    · exact ihu hs
    · rw [← minMaxTree_append_cons hm hu, inorder_minMaxTree]
    · exact ihv hs

/-- The hypotheses of `List.minMaxTree_append_cons` hold at every vertex of a min-max tree. -/
private theorem of_node_mem_inorderSubtrees_minMaxTree {l : List α} {m : α} {s t : BinaryTree α}
    (h : node m s t ∈ l.minMaxTree.inorderSubtrees) :
    ((∀ x ∈ t.inorder, m ≤ x) ∨ ∀ x ∈ t.inorder, x ≤ m) ∧
      ∀ x ∈ s.inorder, (∃ y ∈ m :: t.inorder, y < x) ∧ ∃ y ∈ m :: t.inorder, x < y := by
  have h := minMaxTree_inorder_of_mem_inorderSubtrees h
  obtain ⟨u, m', v, hl, hm, hu⟩ :=
    exists_eq_append_cons_forall_le_or_forall_ge (l := (node m s t).inorder) (by simp)
  rw [hl, minMaxTree_append_cons hm hu, node.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simpa only [inorder_minMaxTree] using ⟨hm, hu⟩

/-- Every vertex `m` of a min-max tree is the first least or the first greatest letter of the
subtree rooted at `m`: either `m` is smaller than the letters of its left subtree and at most those
of its right subtree, or `m` is larger than the former and at least the latter. -/
theorem forall_lt_and_le_or_forall_gt_and_ge_of_node_mem_inorderSubtrees_minMaxTree {l : List α}
    {m : α} {s t : BinaryTree α} (h : node m s t ∈ l.minMaxTree.inorderSubtrees) :
    ((∀ x ∈ s.inorder, m < x) ∧ ∀ x ∈ t.inorder, m ≤ x) ∨
      (∀ x ∈ s.inorder, x < m) ∧ ∀ x ∈ t.inorder, x ≤ m := by
  obtain ⟨hm, hs⟩ := of_node_mem_inorderSubtrees_minMaxTree h
  refine hm.imp (fun hm ↦ ⟨fun x hx ↦ ?_, hm⟩) fun hm ↦ ⟨fun x hx ↦ ?_, hm⟩
  · obtain ⟨y, hy, hyx⟩ := (hs x hx).1
    exact (forall_mem_cons.2 ⟨le_rfl, hm⟩ y hy).trans_lt hyx
  · obtain ⟨y, hy, hxy⟩ := (hs x hx).2
    exact hxy.trans_le (forall_mem_cons (p := (· ≤ m)).2 ⟨le_rfl, hm⟩ y hy)

/-- In a min-max tree, every letter of the left subtree of a vertex `m` lies strictly between two
letters each of which is `m` or in the right subtree of `m`. -/
theorem exists_lt_and_exists_gt_of_node_mem_inorderSubtrees_minMaxTree {l : List α} {m : α}
    {s t : BinaryTree α} (h : node m s t ∈ l.minMaxTree.inorderSubtrees) {x : α}
    (hx : x ∈ s.inorder) : (∃ y ∈ m :: t.inorder, y < x) ∧ ∃ y ∈ m :: t.inorder, x < y :=
  (of_node_mem_inorderSubtrees_minMaxTree h).2 x hx

/-- In a min-max tree, a vertex without a right child has no left child. -/
theorem left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil {l : List α}
    {s : BinaryTree α} (hs : s ∈ l.minMaxTree.inorderSubtrees) (h : s.right = .nil) :
    s.left = .nil := by
  cases s with
  | nil => rfl
  | node m s t =>
    -- Without letters after `m`, a letter before `m` would be both larger and smaller than `m`.
    rw [right] at h
    subst h
    rw [left, ← inorder_eq_nil_iff, eq_nil_iff_forall_not_mem]
    intro x hx
    have h := exists_lt_and_exists_gt_of_node_mem_inorderSubtrees_minMaxTree hs hx
    simp only [inorder_nil, mem_singleton, exists_eq_left] at h
    exact h.1.asymm h.2

/-- Let `m` be a vertex of the min-max tree of a word with distinct letters. A permutation of the
letters that moves only `m` and the letters of the right subtree of `m`, is strictly increasing or
strictly decreasing on that right subtree, and moves `m` to a least or a greatest of these letters,
relabels the tree. -/
theorem minMaxTree_map_perm_of_node_mem_inorderSubtrees {l : List α} (hl : l.Nodup) {m : α}
    {s t : BinaryTree α} (h : node m s t ∈ l.minMaxTree.inorderSubtrees) {f : Equiv.Perm α}
    (hf : ∀ x ∉ m :: t.inorder, f x = x)
    (ht : StrictMonoOn f {x | x ∈ t.inorder} ∨ StrictAntiOn f {x | x ∈ t.inorder})
    (hm : (∀ x ∈ t.inorder, f m ≤ f x) ∨ ∀ x ∈ t.inorder, f x ≤ f m) :
    (l.map f).minMaxTree = l.minMaxTree.map f := by
  -- `f` permutes the letters of every word that contains all moved letters or none of them.
  have hperm {w : List α} (hw : m :: t.inorder ⊆ w ∨ ∀ x ∈ w, f x = x) (y : α) :
      y ∈ w.map f ↔ y ∈ w := by
    obtain hw | hw := hw
    · have := Set.ext_iff.1 (Set.image_perm (s := {x | x ∈ w}) (σ := f)
        fun x hx ↦ hw (not_not.1 fun h ↦ hx (hf x h))) y
      simpa only [Set.mem_image, Set.mem_ofPred_eq, ← mem_map] using this
    · rw [map_congr_left hw, map_id']
  have hsub {w : List α} (h : node m s t ∈ w.minMaxTree.inorderSubtrees) : m :: t.inorder ⊆ w :=
    inorder_minMaxTree w ▸ (cons_inorder_infix_of_node_mem_inorderSubtrees h).subset
  -- Where `f` fixes every letter, it relabels the tree because it is increasing.
  have hfix {w : List α} (hw : ∀ x ∈ w, f x = x) : (w.map f).minMaxTree = w.minMaxTree.map f :=
    minMaxTree_map <| .inl <| strictMonoOn_id.congr fun x hx ↦ (hw x hx).symm
  induction l using induction_on_min_max with
  | nil => simp at h
  | append_cons u a v ha hu ihu ihv =>
    have hdisj := nodup_append.1 hl
    -- It is enough to treat `u` and `v`, and to see where the letters go.
    suffices H : ((u.map f).minMaxTree = u.minMaxTree.map f ∧
        (v.map f).minMaxTree = v.minMaxTree.map f) ∧
        ((∀ x ∈ v, f a ≤ f x) ∨ ∀ x ∈ v, f x ≤ f a) ∧
        (m :: t.inorder ⊆ u ∨ ∀ x ∈ u, f x = x) ∧
        (m :: t.inorder ⊆ a :: v ∨ ∀ x ∈ a :: v, f x = x) by
      obtain ⟨⟨hu', hv'⟩, ha', h₁, h₂⟩ := H
      rw [minMaxTree_append_cons ha hu, BinaryTree.map, ← hu', ← hv', map_append, map_cons]
      refine minMaxTree_append_cons (by simpa only [forall_mem_map]) ?_
      simpa only [← map_cons, hperm h₁, hperm h₂] using hu
    rw [minMaxTree_append_cons ha hu, inorderSubtrees_node, mem_append, mem_cons] at h
    obtain h | h | h := h
    · -- `m` is a letter of `u`.
      have hav : ∀ x ∈ a :: v, f x = x := fun x hx ↦
        hf x fun h' ↦ hdisj.2.2 x (hsub h h') x hx rfl
      have hv : ∀ x ∈ v, f x = x := fun x hx ↦ hav x (mem_cons_of_mem _ hx)
      refine ⟨⟨ihu hdisj.1 h, hfix hv⟩, ?_, .inl (hsub h), .inr hav⟩
      rw [hav a mem_cons_self]
      exact ha.imp (fun ha x hx ↦ (ha x hx).trans_eq (hv x hx).symm)
        fun ha x hx ↦ (hv x hx).trans_le (ha x hx)
    · -- `m` is the root, and its right subtree consists of the letters of `v`.
      obtain ⟨rfl, rfl, rfl⟩ := node.inj h
      rw [inorder_minMaxTree] at hf ht hm
      have hu : ∀ x ∈ u, f x = x := fun x hx ↦ hf x fun h' ↦ hdisj.2.2 x hx x h' rfl
      exact ⟨⟨hfix hu, minMaxTree_map ht⟩, hm, .inr hu, by simp⟩
    · -- `m` is a letter of `v`.
      have hav := nodup_cons.1 hdisj.2.1
      have hu : ∀ x ∈ u, f x = x := fun x hx ↦
        hf x fun h' ↦ hdisj.2.2 x hx x (mem_cons_of_mem _ (hsub h h')) rfl
      have hv (x : α) (hx : x ∈ v) : f x ∈ v := (hperm (.inl (hsub h)) _).1 (mem_map_of_mem hx)
      refine ⟨⟨hfix hu, ihv hav.2 h⟩, ?_, .inr hu, .inl ((hsub h).trans (subset_cons_self _ _))⟩
      rw [hf a fun h' ↦ hav.1 (hsub h h')]
      exact ha.imp (fun ha x hx ↦ ha _ (hv x hx)) fun ha x hx ↦ ha _ (hv x hx)

/-- If the vertex of `M(l)` at the position `i` has two children and the next letter is a
different one, then exactly one of the positions `i - 1` and `i` is a descent of `l`. It is enough
to ask for a left child, by `List.left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil`. -/
theorem sub_one_mem_descentSet_get_iff_of_left_getElem_inorderSubtrees_ne_nil {l : List α} {i : ℕ}
    (hi : i < l.minMaxTree.inorderSubtrees.length)
    (h : l.minMaxTree.inorderSubtrees[i].left ≠ .nil) (hne : l[i]? ≠ l[i + 1]?) :
    i - 1 ∈ descentSet l.get ↔ i ∉ descentSet l.get := by
  have hr := mt (left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil (getElem_mem hi)) h
  obtain ⟨p, q, hpq, hp⟩ :=
    exists_inorder_eq_append_inorder_getElem_inorderSubtrees l.minMaxTree hi
  have hmem := getElem_mem hi
  generalize l.minMaxTree.inorderSubtrees[i] = s at *
  cases s with
  | nil => simp at h
  | node m s t =>
    simp only [left, right, ne_eq, ← inorder_eq_nil_iff] at h hr hp
    obtain ⟨u, b, hu⟩ := (eq_nil_or_concat' s.inorder).resolve_left h
    obtain ⟨c, v, hv⟩ := exists_cons_of_ne_nil hr
    have hm := forall_lt_and_le_or_forall_gt_and_ge_of_node_mem_inorderSubtrees_minMaxTree hmem
    rw [← length_inorder, hu] at hp
    rw [inorder_minMaxTree, inorder_node, hu, hv] at hpq
    -- The word is `… b m c …`, with `m` at the position `i`.
    have hl : l = (p ++ (u ++ [b])) ++ m :: c :: (v ++ q) := by simpa using hpq
    have hi : i = (p ++ (u ++ [b])).length := by rw [length_append, hp]
    have hdb : i - 1 ∈ descentSet l.get ↔ m < b := by
      have hi' : i - 1 = (p ++ u).length := by
        simp only [length_append, length_singleton] at hp ⊢
        omega
      have hl' : l = (p ++ u) ++ b :: m :: (c :: v ++ q) := by simpa using hpq
      rw [hi', hl', length_mem_descentSet_get_append_cons_cons]
    have hdc : i ∈ descentSet l.get ↔ c < m := by
      rw [hi, hl, length_mem_descentSet_get_append_cons_cons]
    have hmc : m ≠ c := by
      rintro rfl
      exact hne (by rw [hi, hl]; simp [-append_assoc])
    rw [hdb, hdc]
    rcases hm with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · -- `m` is smaller than `b` and at most `c`.
      exact iff_of_true (hs b (by simp [hu])) (ht c (by simp [hv])).not_gt
    · -- `m` is larger than `b` and larger than `c`.
      exact iff_of_false (hs b (by simp [hu])).not_gt
        (not_not.2 ((ht c (by simp [hv])).lt_of_ne hmc.symm))

/-- If the vertex `u i` in the min-max tree of the word `u 0, …, u (n - 1)` has two children and the
letters are distinct, as for the word of a permutation, then exactly one of `i - 1` and `i` is a
descent of `u`. It is enough to ask for a left child, by
`List.left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil`. -/
theorem _root_.Function.Injective.sub_one_mem_descentSet_iff_of_left_getElem_inorderSubtrees_ne_nil
    {n : ℕ} {u : Fin n → α} (hu : Function.Injective u) {i : Fin n}
    (h : ((ofFn u).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).left ≠ .nil) :
    (i : ℕ) - 1 ∈ descentSet u ↔ (i : ℕ) ∉ descentSet u := by
  rw [← descentSet_get_ofFn u]
  exact sub_one_mem_descentSet_get_iff_of_left_getElem_inorderSubtrees_ne_nil _ h <|
    mt ((nodup_ofFn.2 hu).getElem?_inj (by simp)).1 (Nat.succ_ne_self i).symm

end List
