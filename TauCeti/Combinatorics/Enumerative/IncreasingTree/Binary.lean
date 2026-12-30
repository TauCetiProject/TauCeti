/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian
public import TauCeti.Data.Tree.Parent
import TauCeti.Combinatorics.Enumerative.ListStatistics
import TauCeti.Data.List.InductionOnMin
import TauCeti.GroupTheory.Perm.List

/-!
# Increasing binary trees

A binary tree labeled by an ordered type is *increasing* when every label is smaller than the labels
of its children. A word `l` over a linearly ordered type has a tree `T(l)`: the root of `T(l)` is
the least letter `m` of `l`, and if `l = u ++ m :: v` for the first occurrence of `m`, then its
subtrees are `T(u)` and `T(v)`. Reading the labels of `T(l)` in symmetric order gives back `l`. If
the letters of `l` are distinct, then `T(l)` is increasing, and every increasing tree arises as the
tree of its symmetric order.

Applied to the words `σ 0, …, σ (n - 1)` of the permutations of `Fin n`, this gives a bijection
from the permutations of `Fin n` to the increasing binary trees with vertices labeled by `Fin n`.
There are therefore `n!` such trees. The tree `T(l)` has as many vertices with a left child as `l`
has descents, so the trees in which `k` vertices have a left child are counted by an Eulerian
number.

## Main definitions

* `BinaryTree.IsIncreasing t`: the labels of `t` increase from each vertex to its children.
* `List.increasingTree l`: the tree `T(l)` of the word `l`.
* `TauCeti.increasingBinaryTrees n`: the set of increasing binary trees in which each element of
  `Fin n` labels exactly one vertex.
* `TauCeti.permEquivIncreasingBinaryTrees n`: the bijection from the permutations of `Fin n` to
  `increasingBinaryTrees n`.

## Main results

* `BinaryTree.isIncreasing_iff_forall_isParent`: a tree is increasing exactly when every parent is
  smaller than its children.
* `List.increasingTree_append_cons`: the recursion for `T(l)`.
* `List.inorder_increasingTree`, `BinaryTree.IsIncreasing.increasingTree_inorder`: the symmetric
  order of `T(l)` is `l`, and an increasing tree is the tree of its symmetric order.
* `TauCeti.root?_eq_some_zero_of_mem_increasingBinaryTrees`: the root of an increasing binary tree
  labeled by `Fin (n + 1)` is `0`.
* `TauCeti.ncard_increasingBinaryTrees`: there are `n!` increasing binary trees on `Fin n`.
* `TauCeti.ncard_sep_increasingBinaryTrees`: the trees with a given property are counted by the
  permutations whose tree has it.
* `List.numLeftChildren_increasingTree`, `List.numLeftChildren_increasingTree_ofFn`: `T(l)` has as
  many vertices with a left child as `l` has descents, for words given as lists or as functions.
* `TauCeti.ncard_increasingBinaryTrees_numLeftChildren_eq`: the increasing binary trees on `Fin n`
  with `k` vertices having a left child are counted by the Eulerian number `A(n, k)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, pp. 51–52, and
  Proposition 1.5.3 (a), (b).
* The statements and most proofs follow `minTree`, `minTree_append_cons`, `symmOrder_minTree`,
  `isIncreasing_minTree`, `minTree_symmOrder`, `bijOn_minTree`, `ncard_increasingBinaryTree_and`,
  `ncard_increasingBinaryTree`, `numWithLeft_minTree_permWord` and
  `ncard_increasingBinaryTree_numWithLeft` in
  `EnumerativeCombinatorics/Permutation/IncreasingTree.lean`, and `IsIncreasing` and
  `IsIncreasingBinaryTree` in `EnumerativeCombinatorics/Definitions.lean`, of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There the letters are natural numbers, and the
  vertices with a left child are counted by describing the children of each vertex; here the count
  is an induction on the word, which also allows repeated letters. `IsIncreasing.lt_of_isParent`
  follows `lt_of_mem_treeEdges` in
  `EnumerativeCombinatorics/Permutation/UnorderedBinaryTree.lean` there, and the lemmas on the
  labels and the root of a tree in `increasingBinaryTrees n` follow
  `isIncreasingBinaryTree_iff`, `nodup_of_isIncreasingBinaryTree` and `rootLabel_eq_one` in
  `EnumerativeCombinatorics/Permutation/FlipEquivalence.lean` there.
-/

public section

open Finset TauCeti
open scoped Nat

namespace BinaryTree

variable {α β : Type*}

/-- A labeled binary tree is **increasing** when the label of every vertex is smaller than all the
labels below it. Over a preorder it is enough to compare each vertex with its children, see
`BinaryTree.isIncreasing_node_iff_forall_child`. -/
def IsIncreasing [LT α] : BinaryTree α → Prop
  | nil => True
  | node a l r => (∀ x ∈ l.inorder, a < x) ∧ (∀ x ∈ r.inorder, a < x) ∧
      l.IsIncreasing ∧ r.IsIncreasing

section LT

variable [LT α]

@[simp]
theorem isIncreasing_nil : (nil : BinaryTree α).IsIncreasing := trivial

@[simp]
theorem isIncreasing_node {a : α} {l r : BinaryTree α} :
    (node a l r).IsIncreasing ↔ (∀ x ∈ l.inorder, a < x) ∧ (∀ x ∈ r.inorder, a < x) ∧
      l.IsIncreasing ∧ r.IsIncreasing := Iff.rfl

/-- In an increasing tree, the label of a parent is smaller than the label of its child. -/
theorem IsIncreasing.lt_of_isParent {t : BinaryTree α} (ht : t.IsIncreasing) {a b : α}
    (h : t.IsParent a b) : a < b := by
  induction t with
  | nil => exact absurd h (not_isParent_nil a b)
  | node c l r hl hr => grind [isParent_node, isIncreasing_node]

end LT

/-- Over a preorder, `node a l r` is increasing exactly when `a` is smaller than the labels of the
children of the root and both subtrees are increasing. -/
theorem isIncreasing_node_iff_forall_child [Preorder α] {a : α} {l r : BinaryTree α} :
    (node a l r).IsIncreasing ↔ (∀ b l₁ l₂, l = node b l₁ l₂ → a < b) ∧
      (∀ b r₁ r₂, r = node b r₁ r₂ → a < b) ∧ l.IsIncreasing ∧ r.IsIncreasing := by
  have key : ∀ t : BinaryTree α, t.IsIncreasing →
      ((∀ x ∈ t.inorder, a < x) ↔ ∀ b t₁ t₂, t = node b t₁ t₂ → a < b) := by
    rintro (_ | ⟨b, t₁, t₂⟩) ht
    · simp
    · obtain ⟨h₁, h₂, -, -⟩ := isIncreasing_node.1 ht
      grind [inorder_node]
  rw [isIncreasing_node]
  grind

/-- Over a preorder, a tree is increasing exactly when the label of every parent is smaller than the
labels of its children. -/
theorem isIncreasing_iff_forall_isParent [Preorder α] {t : BinaryTree α} :
    t.IsIncreasing ↔ ∀ a b, t.IsParent a b → a < b := by
  refine ⟨fun ht _ _ ↦ ht.lt_of_isParent, fun h ↦ ?_⟩
  induction t with
  | nil => exact isIncreasing_nil
  | node c l r hl hr => grind [isParent_node, isIncreasing_node_iff_forall_child, root?_node]

/-- If a minimal element is a label of an increasing tree, then it is the label of the root. -/
theorem IsIncreasing.root?_eq_some_of_isMin [Preorder α] {t : BinaryTree α} (ht : t.IsIncreasing)
    {a : α} (ha : a ∈ t.inorder) (hmin : IsMin a) : t.root? = some a := by
  cases t with
  | nil => simp at ha
  | node c l r => grind [inorder_node, isIncreasing_node, root?_node, hmin.not_lt]

/-- Relabeling an increasing tree along a strictly monotone map gives an increasing tree. -/
theorem IsIncreasing.map [Preorder α] [Preorder β] {f : α → β} (hf : StrictMono f)
    {t : BinaryTree α} (ht : t.IsIncreasing) : (t.map f).IsIncreasing := by
  induction t with
  | nil => simp [BinaryTree.map]
  | node a l r hl hr =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isIncreasing_node.1 ht
    simpa [BinaryTree.map, hl h₃, hr h₄] using
      ⟨fun x hx ↦ hf (h₁ x hx), fun x hx ↦ hf (h₂ x hx)⟩

end BinaryTree

namespace List

open BinaryTree

variable {α β : Type*} [LinearOrder α]

/-- The binary tree `T(l)` of a word `l`: it is empty if `l` is, and if `m` is the least letter of
`l` and `l = u ++ m :: v` for the first occurrence of `m`, then `T(l)` has the root `m` with left
subtree `T(u)` and right subtree `T(v)`. -/
def increasingTree (l : List α) : BinaryTree α :=
  if h : 0 < l.length then
    node (l.minimum_of_length_pos h) (l.take (l.idxOf (l.minimum_of_length_pos h))).increasingTree
      (l.drop (l.idxOf (l.minimum_of_length_pos h) + 1)).increasingTree
  else .nil
termination_by l.length
decreasing_by
  · have := idxOf_lt_length_of_mem (minimum_of_length_pos_mem h)
    simpa
  · simp only [length_drop]
    omega

@[simp]
theorem increasingTree_nil : ([] : List α).increasingTree = .nil := by
  rw [increasingTree]
  simp

/-- The recursion for `T(l)`: if `m` is smaller than every letter of `u` and at most every letter of
`v`, then `T(u ++ m :: v)` has the root `m` and the subtrees `T(u)` and `T(v)`. -/
theorem increasingTree_append_cons {u v : List α} {m : α} (hu : ∀ x ∈ u, m < x)
    (hv : ∀ x ∈ v, m ≤ x) :
    (u ++ m :: v).increasingTree = node m u.increasingTree v.increasingTree := by
  have h : 0 < (u ++ m :: v).length := by simp
  have hmin : (u ++ m :: v).minimum_of_length_pos h = m :=
    WithTop.coe_injective <| by
      rw [coe_minimum_of_length_pos, minimum_eq_coe_iff]
      grind
  have hidx : (u ++ m :: v).idxOf m = u.length := by
    rw [idxOf_append_of_notMem fun hm ↦ lt_irrefl m (hu m hm), idxOf_cons_self, add_zero]
  rw [increasingTree, dite_eq_left h, hmin, hidx]
  simp

/-- If the first letter `m` of a word is a least letter, then the root `m` of its tree has no left
child, and its right subtree is the tree of the rest of the word. -/
theorem increasingTree_cons {m : α} {v : List α} (hv : ∀ x ∈ v, m ≤ x) :
    (m :: v).increasingTree = node m .nil v.increasingTree := by
  simpa using increasingTree_append_cons (u := []) (by simp) hv

@[simp]
theorem increasingTree_singleton (a : α) : [a].increasingTree = node a .nil .nil := by
  simpa using increasingTree_cons (v := []) (by simp)

/-- The symmetric order of `T(l)` is `l`. -/
@[simp]
theorem inorder_increasingTree (l : List α) : l.increasingTree.inorder = l := by
  induction l using induction_on_min with
  | nil => simp
  | append_cons u m v hu hv ihu ihv =>
    rw [increasingTree_append_cons hu hv, inorder_node, ihu, ihv]

/-- A word is determined by its tree. -/
theorem increasingTree_injective : Function.Injective (increasingTree (α := α)) :=
  Function.LeftInverse.injective inorder_increasingTree

@[simp]
theorem increasingTree_inj {l l' : List α} : l.increasingTree = l'.increasingTree ↔ l = l' :=
  increasingTree_injective.eq_iff

@[simp]
theorem increasingTree_eq_nil_iff {l : List α} : l.increasingTree = .nil ↔ l = [] := by
  rw [← inorder_eq_nil_iff, inorder_increasingTree]

/-- `T(l)` has as many vertices as `l` has letters. -/
@[simp]
theorem numNodes_increasingTree (l : List α) : l.increasingTree.numNodes = l.length := by
  rw [← length_inorder, inorder_increasingTree]

/-- Relabeling the letters along a strictly monotone map relabels the tree. -/
theorem increasingTree_map [LinearOrder β] {f : α → β} (hf : StrictMono f) (l : List α) :
    (l.map f).increasingTree = l.increasingTree.map f := by
  induction l using induction_on_min with
  | nil => simp [BinaryTree.map]
  | append_cons u m v hu hv ihu ihv =>
    rw [increasingTree_append_cons hu hv, map_append, map_cons, increasingTree_append_cons
      (by simpa using fun x hx ↦ hf (hu x hx)) (by simpa using fun x hx ↦ hf.monotone (hv x hx)),
      BinaryTree.map, ihu, ihv]

/-- If the letters of `l` are distinct, then the tree `T(l)` is increasing. -/
theorem Nodup.isIncreasing_increasingTree {l : List α} (hl : l.Nodup) :
    l.increasingTree.IsIncreasing := by
  induction l using induction_on_min with
  | nil => simp
  | append_cons u m v hu hv ihu ihv =>
    rw [increasingTree_append_cons hu hv, isIncreasing_node, inorder_increasingTree,
      inorder_increasingTree]
    have hm : m ∉ v := hl.of_append_right.notMem
    exact ⟨hu, fun x hx ↦ (hv x hx).lt_of_ne (ne_of_mem_of_not_mem hx hm).symm,
      ihu hl.of_append_left, ihv hl.of_append_right.of_cons⟩

/-- An increasing tree is the tree of its symmetric order. -/
@[simp]
theorem _root_.BinaryTree.IsIncreasing.increasingTree_inorder {t : BinaryTree α}
    (ht : t.IsIncreasing) : t.inorder.increasingTree = t := by
  induction t with
  | nil => simp
  | node a l r hl hr =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isIncreasing_node.1 ht
    rw [inorder_node, increasingTree_append_cons h₁ fun x hx ↦ (h₂ x hx).le, hl h₃, hr h₄]

/-- **The left children of `T(l)` count the descents of `l`.** -/
@[simp]
theorem numLeftChildren_increasingTree (l : List α) :
    l.increasingTree.numLeftChildren = #(descentSet l.get) := by
  induction l using induction_on_min with
  | nil => simp [descentSet_eq_empty_of_le_one]
  | append_cons u m v hu hv ihu ihv =>
    have hhead : ¬ v.headD m < m := by cases v <;> simp_all
    rw [increasingTree_append_cons hu hv, card_descentSet_get_append_cons,
      card_descentSet_get_cons, ite_eq_right hhead, ← ihu, ← ihv]
    rcases u.eq_nil_or_concat' with rfl | ⟨u, b, rfl⟩
    · simp
    · have hne : (u ++ [b]).increasingTree ≠ .nil := by simp [-append_eq_nil_iff]
      rw [numLeftChildren_node_of_ne_nil _ hne, getLastD_concat, ite_eq_left (hu b (by simp)),
        add_zero]

/-- The number of vertices with a left child in the tree of the word `u 0, …, u (n - 1)` is the
number of descents of `u`. -/
theorem numLeftChildren_increasingTree_ofFn {n : ℕ} (u : Fin n → α) :
    (ofFn u).increasingTree.numLeftChildren = #(descentSet u) := by
  rw [numLeftChildren_increasingTree, descentSet_get_ofFn]

end List

namespace TauCeti

/-- The set `I_n` of increasing binary trees in which each element of `Fin n` is the label of
exactly one vertex. -/
def increasingBinaryTrees (n : ℕ) : Set (BinaryTree (Fin n)) :=
  {t | t.IsIncreasing ∧ t.inorder.Perm (List.finRange n)}

@[simp]
theorem mem_increasingBinaryTrees {n : ℕ} {t : BinaryTree (Fin n)} :
    t ∈ increasingBinaryTrees n ↔ t.IsIncreasing ∧ t.inorder.Perm (List.finRange n) := Iff.rfl

/-- The labels of a tree in `increasingBinaryTrees n` are distinct. -/
theorem nodup_inorder_of_mem_increasingBinaryTrees {n : ℕ} {t : BinaryTree (Fin n)}
    (ht : t ∈ increasingBinaryTrees n) : t.inorder.Nodup :=
  ht.2.nodup_iff.2 (List.nodup_finRange n)

/-- Every element of `Fin n` is a label of a tree in `increasingBinaryTrees n`. -/
theorem mem_inorder_of_mem_increasingBinaryTrees {n : ℕ} {t : BinaryTree (Fin n)}
    (ht : t ∈ increasingBinaryTrees n) (i : Fin n) : i ∈ t.inorder :=
  ht.2.mem_iff.2 (List.mem_finRange i)

/-- The root of a tree in `increasingBinaryTrees (n + 1)` is `0`. -/
theorem root?_eq_some_zero_of_mem_increasingBinaryTrees {n : ℕ} {t : BinaryTree (Fin (n + 1))}
    (ht : t ∈ increasingBinaryTrees (n + 1)) : t.root? = some 0 :=
  ht.1.root?_eq_some_of_isMin (mem_inorder_of_mem_increasingBinaryTrees ht 0)
    fun b _ ↦ Fin.zero_le b

/-- **Permutations are increasing binary trees**: sending `σ` to the tree `T(σ)` of the word
`σ 0, …, σ (n - 1)` is a bijection from the permutations of `Fin n` to the increasing binary trees
labeled by `Fin n`. The inverse reads the labels in symmetric order. -/
def permEquivIncreasingBinaryTrees (n : ℕ) : Equiv.Perm (Fin n) ≃ increasingBinaryTrees n :=
  (permutationWordEquiv n).trans
    { toFun w := ⟨w.val.increasingTree,
        (w.property.nodup_iff.2 (List.nodup_finRange n)).isIncreasing_increasingTree, by
          simpa using w.property⟩
      invFun t := ⟨t.val.inorder, t.property.2⟩
      left_inv w := by simp
      right_inv t := Subtype.ext t.property.1.increasingTree_inorder }

@[simp]
theorem coe_permEquivIncreasingBinaryTrees_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEquivIncreasingBinaryTrees n σ : BinaryTree (Fin n)) = (List.ofFn σ).increasingTree := by
  simp [permEquivIncreasingBinaryTrees]

/-- The word of the permutation of an increasing binary tree is its symmetric order. -/
@[simp]
theorem ofFn_permEquivIncreasingBinaryTrees_symm {n : ℕ} (t : increasingBinaryTrees n) :
    List.ofFn ((permEquivIncreasingBinaryTrees n).symm t) = t.val.inorder := by
  rw [← List.inorder_increasingTree (List.ofFn _), ← coe_permEquivIncreasingBinaryTrees_apply,
    Equiv.apply_symm_apply]

/-- There are finitely many increasing binary trees labeled by `Fin n`. -/
theorem finite_increasingBinaryTrees (n : ℕ) : (increasingBinaryTrees n).Finite :=
  have := Finite.of_equiv _ (permEquivIncreasingBinaryTrees n)
  Set.toFinite _

/-- There are `n!` increasing binary trees labeled by `Fin n`. -/
theorem ncard_increasingBinaryTrees (n : ℕ) : (increasingBinaryTrees n).ncard = n ! := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (permEquivIncreasingBinaryTrees n), Nat.card_perm,
    Nat.card_fin]

/-- The number of increasing binary trees labeled by `Fin n` with a property `p` is the number of
permutations of `Fin n` whose tree has the property `p`. -/
theorem ncard_sep_increasingBinaryTrees {n : ℕ} (p : BinaryTree (Fin n) → Prop)
    [DecidablePred fun σ : Equiv.Perm (Fin n) ↦ p (List.ofFn σ).increasingTree] :
    {t ∈ increasingBinaryTrees n | p t}.ncard =
      #{σ : Equiv.Perm (Fin n) | p (List.ofFn σ).increasingTree} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr <| (Equiv.Set.sep (increasingBinaryTrees n) p).trans <|
    ((permEquivIncreasingBinaryTrees n).subtypeEquiv fun σ ↦ by
      rw [Set.mem_ofPred_eq, coe_permEquivIncreasingBinaryTrees_apply]).symm

/-- The increasing binary trees labeled by `Fin n` in which exactly `k` vertices have a left child
are counted by the Eulerian number `A(n, k)`, the number of permutations of `Fin n` with `k`
descents. In Stanley's indexing, for `n ≥ 1`, this is `A(n, k + 1)`. -/
theorem ncard_increasingBinaryTrees_numLeftChildren_eq (n k : ℕ) :
    {t ∈ increasingBinaryTrees n | t.numLeftChildren = k}.ncard = eulerianNumber n k := by
  simp only [ncard_sep_increasingBinaryTrees, List.numLeftChildren_increasingTree_ofFn,
    Equiv.Perm.card_descentSet, eulerianNumber_def]

end TauCeti
