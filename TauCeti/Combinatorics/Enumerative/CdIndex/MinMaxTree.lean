/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.Expansion
public import TauCeti.Combinatorics.Enumerative.MinMaxTree
import TauCeti.Combinatorics.Enumerative.ListStatistics

/-!
# The cd-word of a min-max tree

A binary tree has a word in two letters `c` and `d`: reading its vertices in symmetric order, write
`c` for a vertex with a right child and no left child, `d` for a vertex with two children, and
nothing for the other vertices. For the min-max tree `M(σ)` of a permutation `σ`
(`List.minMaxTree`) this is Stanley's monomial `Φ_σ`, and the sum of these monomials over the
alternating permutations is the `cd`-index of the symmetric group.

In a min-max tree a vertex with a left child has a right child too. For the trees with this
property, the `cd`-word records the shape in a simple way. If `c` has weight `1` and `d` has weight
`2`, the word of a nonempty tree with `n` vertices has weight `n - 1`. If the letters `c` and `d`
take one and two of the places `1, …, n - 1`, then the letter `d` of a vertex with two children at
the position `i`, counted from `0`, takes the places `i` and `i + 1`. In a word with distinct
letters, or only with no two equal letters next to each other, exactly one of these two places is a
descent, with descents counted from `1`. So the first places of the letters `d` lie in the set
`ω(S)` (`Nat.omegaSet`) of the descent set `S`, and the word `u_S` in `a` and `b` is one of the
words in the expansion of the `cd`-word under `c = a + b`, `d = ab + ba`.

The letters are `c = 0` and `d = 1` in `Fin 2`, as for `TauCeti.cdSubst`.

## Main definitions

* `BinaryTree.cdLetter t`: the letter, if any, of the root of `t`.
* `BinaryTree.cdWord t`: the word in `c` and `d` of the tree `t`.

## Main results

* `BinaryTree.cdWord_node`: the recursion for the word of a tree.
* `BinaryTree.cdWord_map`: the word only depends on the shape of the tree.

In the next three items, the statement for `BinaryTree` is about any tree in which every vertex with
a left child has a right child, and the statement for `List` is about a min-max tree.

* `BinaryTree.sum_map_cdWord_add_one`, `List.sum_map_cdWord_minMaxTree`: the word of a nonempty tree
  has weight one less than the number of vertices.
* `BinaryTree.mem_dPositions_cdWord_iff`, `List.mem_dPositions_cdWord_minMaxTree_iff`: the first
  places of the letters `d` are the positions of the vertices with two children.
* `BinaryTree.length_cdWord_eq_countP_one_lt_numNodes`, `List.length_cdWord_minMaxTree`: the word
  has one letter for each vertex with at least one child.

For min-max trees and descents:

* `List.IsChain.dPositions_cdWord_minMaxTree_subset_omegaSet`,
  `Function.Injective.dPositions_cdWord_minMaxTree_subset_omegaSet`: if consecutive letters are
  different, the first places of the letters `d` lie in `ω(S)`, where `S` is the descent set. The
  second is for injective functions, such as permutations.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, pp. 58–61.
* AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, in the directory
  `EnumerativeCombinatorics/Permutation/CDIndex/`. The definitions follow `cdWord` in
  `PsiOperator.lean` and `patternCDLetter`, `patternCDWord` and `childPatterns` in
  `MEquivalence.lean`. The results follow `childPatterns_map`,
  `IsMinMaxPatterns.length_patternCDWord`, `numInternal_eq_length_patternCDWord`,
  `IsMinMaxPatterns.cdWeight_patternCDWord`, `IsMinMaxPatterns.abWordOfSet_mem_cdSubstSupport_iff`
  and `descentSet_mem_descentClassSets` in `MEquivalence.lean`, and `dPositions`,
  `mem_dPositions_iff` and `dPositions_subset_omega_iff` in `BetaDescent.lean`. There the shape of a
  tree is encoded as a list of pairs of truth values, and here the statements are inductions on
  trees.
-/

public section

open Finset TauCeti

namespace BinaryTree

variable {α β : Type*} {t : BinaryTree α}

/-- The letter of the root of a binary tree: `c = 0` if the root has a right child and no left
child, `d = 1` if it has two children, and none otherwise. -/
def cdLetter : BinaryTree α → Option (Fin 2)
  | node _ nil (node _ _ _) => some 0
  | node _ (node _ _ _) (node _ _ _) => some 1
  | _ => none

@[simp]
theorem cdLetter_nil : (nil : BinaryTree α).cdLetter = none := (rfl)

@[simp]
theorem cdLetter_node_nil_right (a : α) (l : BinaryTree α) : (node a l nil).cdLetter = none := by
  cases l <;> rfl

@[simp]
theorem cdLetter_node_nil_node (a b : α) (l r : BinaryTree α) :
    (node a nil (node b l r)).cdLetter = some 0 := (rfl)

@[simp]
theorem cdLetter_node_node_node (a b c : α) (l₁ r₁ l₂ r₂ : BinaryTree α) :
    (node a (node b l₁ r₁) (node c l₂ r₂)).cdLetter = some 1 := (rfl)

/-- The root has no letter exactly when it has no right child. -/
@[simp]
theorem cdLetter_eq_none_iff : t.cdLetter = none ↔ t.right = nil := by
  rcases t with _ | ⟨_, _ | _, _ | _⟩ <;> simp

/-- The letter of the root is `c` exactly when it has a right child and no left child. -/
@[simp]
theorem cdLetter_eq_some_zero_iff : t.cdLetter = some 0 ↔ t.left = nil ∧ t.right ≠ nil := by
  rcases t with _ | ⟨_, _ | _, _ | _⟩ <;> simp

/-- The letter of the root is `d` exactly when it has two children. -/
@[simp]
theorem cdLetter_eq_some_one_iff : t.cdLetter = some 1 ↔ t.left ≠ nil ∧ t.right ≠ nil := by
  rcases t with _ | ⟨_, _ | _, _ | _⟩ <;> simp

/-- Relabeling a tree does not change the letter of its root. -/
@[simp]
theorem cdLetter_map (f : α → β) (t : BinaryTree α) : (t.map f).cdLetter = t.cdLetter := by
  rcases t with _ | ⟨_, _ | _, _ | _⟩ <;> simp [map]

/-- The **cd-word** of a binary tree: the letters of its vertices in symmetric order, where a vertex
with a right child and no left child has the letter `c = 0`, a vertex with two children has the
letter `d = 1`, and the other vertices have no letter. -/
def cdWord (t : BinaryTree α) : List (Fin 2) :=
  t.inorderSubtrees.filterMap cdLetter

theorem cdWord_def (t : BinaryTree α) : t.cdWord = t.inorderSubtrees.filterMap cdLetter := by
  rw [cdWord]

@[simp]
theorem cdWord_nil : (nil : BinaryTree α).cdWord = [] := by
  simp [cdWord_def]

/-- The recursion for the cd-word: the word of the left subtree, the letter of the root if there is
one, and the word of the right subtree. -/
@[simp]
theorem cdWord_node (a : α) (l r : BinaryTree α) :
    (node a l r).cdWord = l.cdWord ++ ((node a l r).cdLetter.toList ++ r.cdWord) := by
  cases h : (node a l r).cdLetter <;> simp [cdWord_def, h]

/-- The cd-word only depends on the shape of the tree, not on its labels. -/
@[simp]
theorem cdWord_map (f : α → β) (t : BinaryTree α) : (t.map f).cdWord = t.cdWord := by
  simp [cdWord_def, List.filterMap_map]

/-- The cd-word has one letter for each vertex with a right child. -/
theorem length_cdWord (t : BinaryTree α) :
    t.cdWord.length = t.inorderSubtrees.countP fun s ↦ s.right.numNodes ≠ 0 := by
  rw [cdWord_def, List.length_filterMap_eq_countP]
  refine List.countP_congr fun s _ ↦ ?_
  rcases s with _ | ⟨_, _ | _, _ | _⟩ <;> simp

/-- If every vertex with a left child has a right child, then the cd-word has one letter for each
vertex with at least one child, that is, for each vertex whose subtree has more than one vertex. -/
theorem length_cdWord_eq_countP_one_lt_numNodes
    (h : ∀ s ∈ t.inorderSubtrees, s.right = nil → s.left = nil) :
    t.cdWord.length = t.inorderSubtrees.countP fun s ↦ 1 < s.numNodes := by
  rw [length_cdWord]
  refine List.countP_congr fun s hs ↦ ?_
  specialize h s hs
  rcases s with _ | ⟨_, _ | _, _ | _⟩ <;> grind [numNodes, left, right]

/-- If every vertex with a left child has a right child, then the cd-word of a nonempty tree with
`n` vertices has weight `n - 1`, where `c` has weight `1` and `d` has weight `2`. -/
theorem sum_map_cdWord_add_one (h : ∀ s ∈ t.inorderSubtrees, s.right = nil → s.left = nil)
    (ht : t ≠ nil) : (t.cdWord.map ![1, 2]).sum + 1 = t.numNodes := by
  induction t with
  | nil => exact absurd rfl ht
  | node a l r hl hr =>
    simp only [inorderSubtrees_node, List.forall_mem_append, List.forall_mem_cons] at h
    obtain ⟨hl', h, hr'⟩ := h
    rcases l with _ | ⟨b, l₁, l₂⟩ <;> rcases r with _ | ⟨c, r₁, r₂⟩
    · simp
    · rw [cdWord_node, numNodes, ← hr hr' (by simp)]
      generalize (node c r₁ r₂).cdWord = v
      simp [add_comm]
    · simp at h
    · rw [cdWord_node, numNodes, ← hl hl' (by simp), ← hr hr' (by simp)]
      simp only [cdLetter_node_node_node, Option.toList_some, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, Matrix.cons_val_one, Matrix.cons_val_zero]
      omega

/-- If every vertex with a left child has a right child, then the first places of the letters `d` in
the cd-word of a tree are the positions, counted from `0`, of the vertices with two children. For
such a tree it is enough to ask for a left child. -/
theorem mem_dPositions_cdWord_iff
    (h : ∀ s ∈ t.inorderSubtrees, s.right = nil → s.left = nil) {q : ℕ} :
    q ∈ t.cdWord.dPositions ↔
      ∃ hq : q < t.inorderSubtrees.length, t.inorderSubtrees[q].left ≠ nil := by
  suffices h' : q ∈ t.cdWord.dPositions ↔ ∃ s, t.inorderSubtrees[q]? = some s ∧ s.left ≠ nil by
    grind
  induction t generalizing q with
  | nil => simp
  | node a l r hl hr =>
    simp only [inorderSubtrees_node, List.forall_mem_append, List.forall_mem_cons] at h
    obtain ⟨hl', h, hr'⟩ := h
    replace hl {q : ℕ} := hl hl' (q := q)
    replace hr {q : ℕ} := hr hr' (q := q)
    -- The root is at the position `l.numNodes`, one more than the weight of the word of `l`.
    have hw := sum_map_cdWord_add_one hl'
    rw [cdWord_node, inorderSubtrees_node, List.dPositions_append, List.getElem?_append,
      length_inorderSubtrees]
    rcases l with _ | ⟨b, l₁, l₂⟩ <;> rcases r with _ | ⟨c, r₁, r₂⟩
    · grind [List.dPositions_nil, cdLetter_node_nil_right, cdWord_nil, inorderSubtrees_nil, left]
    · simp only [cdLetter_node_nil_node, List.dPositions_append, mem_union, mem_image, hr]
      rcases q with _ | q <;> simp [left]
    · simp at h
    · have hL := length_inorderSubtrees (node b l₁ l₂)
      rw [← hw (by simp)] at hL ⊢
      simp only [cdLetter_node_node_node, List.dPositions_append, mem_union, mem_image, hr, hl]
      generalize (node b l₁ l₂).inorderSubtrees = L, (node c r₁ r₂).inorderSubtrees = R,
        ((node b l₁ l₂).cdWord.map ![1, 2]).sum = m at hL ⊢
      rcases lt_trichotomy q (m + 1) with hq | rfl | hq
      · rw [ite_eq_left hq, or_iff_left]
        rintro ⟨i, hi, rfl⟩
        have : i ≠ 0 := by
          rintro rfl
          simp at hi
        omega
      · simp [left, add_comm 1]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hq
        have hk (i : ℕ) : i + 2 + m = m + 1 + k + 1 ↔ i = k := by omega
        have hm : 1 + m ≠ m + 1 + k + 1 := by omega
        have hk' : m + 1 + k + 1 - (m + 1) = k + 1 := by omega
        rw [ite_eq_right hq.not_gt, List.getElem?_eq_none (by omega), hk']
        simp [-left, hk, hm]

end BinaryTree

namespace List

open BinaryTree

variable {α : Type*} [LinearOrder α]

/-- The cd-word of the min-max tree of a word of length `n` has weight `n - 1`, where `c` has weight
`1` and `d` has weight `2`. -/
@[simp]
theorem sum_map_cdWord_minMaxTree (l : List α) :
    (l.minMaxTree.cdWord.map ![1, 2]).sum = l.length - 1 := by
  obtain rfl | hl := eq_or_ne l []
  · simp
  · rw [← numNodes_minMaxTree, ← sum_map_cdWord_add_one
      (fun _ ↦ left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil) (by simpa using hl),
      Nat.add_sub_cancel]

/-- The first places of the letters `d` in the cd-word of the min-max tree of `l` are the positions,
counted from `0`, of the vertices with two children. It is enough to ask for a left child, by
`List.left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil`. -/
theorem mem_dPositions_cdWord_minMaxTree_iff {l : List α} {q : ℕ} :
    q ∈ l.minMaxTree.cdWord.dPositions ↔
      ∃ hq : q < l.minMaxTree.inorderSubtrees.length,
        l.minMaxTree.inorderSubtrees[q].left ≠ .nil :=
  mem_dPositions_cdWord_iff fun _ ↦ left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil

/-- The cd-word of a min-max tree has one letter for each vertex with at least one child, that is,
for each vertex whose subtree has more than one vertex. -/
theorem length_cdWord_minMaxTree (l : List α) :
    l.minMaxTree.cdWord.length = l.minMaxTree.inorderSubtrees.countP fun s ↦ 1 < s.numNodes :=
  length_cdWord_eq_countP_one_lt_numNodes fun _ ↦
    left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil

/-- For a word `l` in which consecutive letters are different, the first places of the letters `d`
in the cd-word of its min-max tree lie in `ω(S)`, where `S` is the descent set of `l` with positions
counted from `1`. -/
theorem IsChain.dPositions_cdWord_minMaxTree_subset_omegaSet {l : List α}
    (hl : l.IsChain (· ≠ ·)) :
    l.minMaxTree.cdWord.dPositions ⊆ l.length.omegaSet (descentSubset l.get) := by
  intro q hq
  have hq' := dPositions_subset_Ioo _ hq
  rw [sum_map_cdWord_minMaxTree, mem_Ioo] at hq'
  obtain ⟨hql, h⟩ := mem_dPositions_cdWord_minMaxTree_iff.1 hq
  refine Nat.mem_omegaSet.2 ⟨hq', ?_⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq'.1.ne'
  have hne : l[q + 1]? ≠ l[q + 1 + 1]? := by
    rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem (by omega), ne_eq, Option.some_inj]
    exact isChain_iff_getElem.1 hl (q + 1) (by omega)
  simpa using sub_one_mem_descentSet_get_iff_of_left_getElem_inorderSubtrees_ne_nil hql h hne

end List

/-- For a word `u` of length `n` with distinct letters, such as the word of a permutation, the first
places of the letters `d` in the cd-word of its min-max tree lie in `ω(S)`, where `S` is the
descent set of `u` with positions counted from `1`. -/
theorem Function.Injective.dPositions_cdWord_minMaxTree_subset_omegaSet {α : Type*} [LinearOrder α]
    {n : ℕ} {u : Fin n → α} (hu : Function.Injective u) :
    (List.ofFn u).minMaxTree.cdWord.dPositions ⊆ n.omegaSet (descentSubset u) := by
  simpa only [descentSubset_def, List.descentSet_get_ofFn, List.length_ofFn] using
    (List.nodup_ofFn.2 hu).isChain.dPositions_cdWord_minMaxTree_subset_omegaSet
