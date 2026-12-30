/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncreasingTree.Flip
public import TauCeti.Combinatorics.Enumerative.IncreasingTree.OneTwo

/-!
# The parent function of an increasing binary tree

Forgetting which child of a vertex is the left one and which is the right one turns a binary tree
into an unordered rooted tree. An increasing binary tree in which each of `0, 1, …, n` labels
exactly one vertex becomes in this way an increasing (1,2)-tree on `0, 1, …, n`, given by its parent
function `p : Fin n → Fin (n + 1)`, where `p i` is the parent of the vertex `i + 1`.

Every increasing (1,2)-tree arises, and two increasing binary trees give the same one exactly when
they are flip equivalent, that is, when a sequence of exchanges of the two subtrees of a vertex
leads from one to the other. So the flip classes of increasing binary trees correspond to the
increasing (1,2)-trees, and the classes of the trees with `n` vertices are counted by the Euler
zigzag number `E_n`.

## Main definitions

* `BinaryTree.parentFun t`: the parent function of a binary tree `t` labeled by `Fin (n + 1)`.
* `TauCeti.IncreasingFlipClass n`: the flip classes of the trees in
  `TauCeti.increasingBinaryTrees n`.
* `TauCeti.flipClassEquivIncreasingOneTwoTrees n`: the bijection from `IncreasingFlipClass (n + 1)`
  to `TauCeti.increasingOneTwoTrees n`.

## Main results

* `TauCeti.parentFun_eq_iff_isParent`: the parent function of an increasing binary tree gives the
  parent of each vertex other than the root.
* `TauCeti.parentFun_eq_parentFun_iff_flipEquiv`: two increasing binary trees have the same parent
  function exactly when they are flip equivalent.
* `TauCeti.image_parentFun_increasingBinaryTrees`: the parent functions of the increasing binary
  trees on `0, 1, …, n` are the increasing (1,2)-trees on these vertices.
* `TauCeti.natCard_increasingFlipClass`: there are `E_n` flip classes of increasing binary trees
  with `n` vertices.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.2, pp. 56–57, and
  Proposition 1.6.2.
* R. P. Stanley, *A survey of alternating permutations*, Contemporary Mathematics 531 (2010),
  165–196, §3.2, Theorem 3.2.
* The definitions and the statements follow `parentFun`, `treeEdges_eq_parentEdges`,
  `parentFun_mem_oneTwoTrees`, `exists_isIncreasingBinaryTree`, `parentFun_flipAt`,
  `quot_mk_eq_of_parentFun_eq`, `natCard_flipClasses` and `natCard_flipClasses_eq_eulerNumber` in
  `EnumerativeCombinatorics/Permutation/FlipEquivalence.lean`, and `FlipClasses` in
  `EnumerativeCombinatorics/Definitions.lean`, of AxiomMath/EnumerativeCombinatorics by Colin
  Defant (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. As there, a binary tree with
  a given parent function is built by attaching the vertices one at a time.
-/

public section

open Finset

namespace BinaryTree

variable {n : ℕ}

open scoped Classical in
/-- The **parent function** of a binary tree labeled by `Fin (n + 1)`: it sends `i` to the label of
a parent of a vertex labeled `i + 1`, and to `0` if there is none. It is meant for trees in
`TauCeti.increasingBinaryTrees (n + 1)`, where each vertex other than the root `0` has exactly one
parent. -/
noncomputable def parentFun (t : BinaryTree (Fin (n + 1))) (i : Fin n) : Fin (n + 1) :=
  if h : ∃ a, t.IsParent a i.succ then h.choose else 0

/-- If the labels of `t` are distinct and `a` is the parent of `i + 1`, then the parent function of
`t` has the value `a` at `i`. -/
theorem IsParent.parentFun_eq {t : BinaryTree (Fin (n + 1))} (ht : t.inorder.Nodup)
    {a : Fin (n + 1)} {i : Fin n} (h : t.IsParent a i.succ) : t.parentFun i = a := by
  have hex : ∃ a, t.IsParent a i.succ := ⟨a, h⟩
  rw [parentFun, dite_eq_left hex]
  exact hex.choose_spec.left_unique ht h

/-- If `i + 1` has no parent in `t`, then the parent function of `t` has the value `0` at `i`. -/
theorem parentFun_eq_zero_of_forall_not_isParent {t : BinaryTree (Fin (n + 1))} {i : Fin n}
    (h : ∀ a, ¬ t.IsParent a i.succ) : t.parentFun i = 0 := by
  rw [parentFun, dite_eq_right (not_exists.2 h)]

/-- A flip does not change the parent function. -/
@[simp]
theorem parentFun_flip (S : Finset (Fin (n + 1))) (t : BinaryTree (Fin (n + 1))) :
    (t.flip S).parentFun = t.parentFun := by
  have h : (t.flip S).IsParent = t.IsParent := by
    ext a b
    exact isParent_flip
  ext1 i
  rw [parentFun, parentFun, h]

/-- Flip equivalent trees have the same parent function. -/
theorem FlipEquiv.parentFun_eq {s t : BinaryTree (Fin (n + 1))} (h : s.FlipEquiv t) :
    s.parentFun = t.parentFun := by
  obtain ⟨S, rfl⟩ := flipEquiv_def.1 h
  exact (parentFun_flip S s).symm

end BinaryTree

namespace TauCeti

open BinaryTree

variable {n : ℕ}

/-- In an increasing binary tree labeled by `Fin (n + 1)`, the value of the parent function at `i`
is the parent of the vertex `i + 1`. -/
theorem parentFun_eq_iff_isParent {t : BinaryTree (Fin (n + 1))}
    (ht : t ∈ increasingBinaryTrees (n + 1)) {i : Fin n} {a : Fin (n + 1)} :
    t.parentFun i = a ↔ t.IsParent a i.succ := by
  have hnd := nodup_inorder_of_mem_increasingBinaryTrees ht
  refine ⟨?_, fun h ↦ h.parentFun_eq hnd⟩
  rintro rfl
  obtain ⟨b, hb⟩ : ∃ b, t.IsParent b i.succ := by
    by_contra! h
    have hroot := (root?_eq_some_iff_forall_not_isParent hnd).2
      ⟨mem_inorder_of_mem_increasingBinaryTrees ht i.succ, h⟩
    rw [root?_eq_some_zero_of_mem_increasingBinaryTrees ht, Option.some_inj] at hroot
    exact i.succ_ne_zero hroot.symm
  rwa [hb.parentFun_eq hnd]

/-- **The parent function forgets left and right, and nothing else**: two increasing binary trees
labeled by `Fin (n + 1)` have the same parent function exactly when they are flip equivalent. -/
theorem parentFun_eq_parentFun_iff_flipEquiv {s t : BinaryTree (Fin (n + 1))}
    (hs : s ∈ increasingBinaryTrees (n + 1)) (ht : t ∈ increasingBinaryTrees (n + 1)) :
    s.parentFun = t.parentFun ↔ s.FlipEquiv t := by
  refine ⟨fun h ↦ (flipEquiv_iff_of_mem_increasingBinaryTrees hs ht).2 fun a b ↦ ?_,
    FlipEquiv.parentFun_eq⟩
  cases b using Fin.cases with
  | zero =>
    rw [mem_increasingBinaryTrees] at hs ht
    exact iff_of_false (fun h ↦ Fin.not_lt_zero a (hs.1.lt_of_isParent h))
      fun h ↦ Fin.not_lt_zero a (ht.1.lt_of_isParent h)
  | succ i => rw [← parentFun_eq_iff_isParent hs, h, parentFun_eq_iff_isParent ht]

/-- The parent function of an increasing binary tree labeled by `Fin (n + 1)` is an increasing
(1,2)-tree. -/
theorem parentFun_mem_increasingOneTwoTrees {t : BinaryTree (Fin (n + 1))}
    (ht : t ∈ increasingBinaryTrees (n + 1)) : t.parentFun ∈ increasingOneTwoTrees n := by
  have hp i : t.IsParent (t.parentFun i) i.succ := (parentFun_eq_iff_isParent ht).1 rfl
  refine mem_increasingOneTwoTrees.2 ⟨mem_increasingTrees.2 fun i ↦
    Fin.le_castSucc_iff.2 ((mem_increasingBinaryTrees.1 ht).1.lt_of_isParent (hp i)), fun v ↦ ?_⟩
  have hle := (Set.encard_le_encard_of_injOn (s := {i | t.parentFun i = v})
    (t := {b | t.IsParent v b}) (f := Fin.succ) (fun i hi ↦ hi ▸ hp i)
    (Fin.succ_injective n).injOn).trans
      (encard_ofPred_isParent_le_two (nodup_inorder_of_mem_increasingBinaryTrees ht) v)
  rw [← coe_filter_univ, Set.encard_coe_eq_coe_finsetCard] at hle
  exact_mod_cast hle

/-- Every increasing (1,2)-tree on `0, 1, …, n` is the parent function of an increasing binary tree
labeled by `Fin (n + 1)`. -/
theorem exists_mem_increasingBinaryTrees_parentFun_eq {p : Fin n → Fin (n + 1)}
    (hp : p ∈ increasingOneTwoTrees n) : ∃ t ∈ increasingBinaryTrees (n + 1), t.parentFun = p := by
  obtain ⟨hle, hcard⟩ := mem_increasingOneTwoTrees.1 hp
  rw [mem_increasingTrees] at hle
  -- Attach the vertices `1, …, n` one at a time.
  have key (m : Fin (n + 1)) : ∃ t : BinaryTree (Fin (n + 1)), t.inorder.Nodup ∧
      (∀ j, j ∈ t.inorder ↔ j ≤ m) ∧
      ∀ a b, t.IsParent a b ↔ ∃ i, p i = a ∧ i.succ = b ∧ b ≤ m := by
    induction m using Fin.induction with
    | zero => exact ⟨node 0 nil nil, by simp, by simp, by simp [Fin.succ_ne_zero]⟩
    | succ m ih =>
      obtain ⟨t, hnd, hmem, ht⟩ := ih
      have hsub : {x | t.IsParent (p m) x}.Subsingleton := by
        intro x hx y hy
        obtain ⟨i, hi, rfl, him⟩ := (ht _ _).1 hx
        obtain ⟨j, hj, rfl, hjm⟩ := (ht _ _).1 hy
        by_contra hij
        refine (hcard (p m)).not_gt (two_lt_card.2 ⟨i, ?_, j, ?_, m, ?_, ?_⟩) <;> grind
      obtain ⟨s, -, hperm, hs⟩ :=
        exists_forall_isParent_iff_or hnd ((hmem _).2 (hle m)) hsub m.succ
      refine ⟨s, hperm.nodup_iff.2 (List.nodup_cons.2 ⟨?_, hnd⟩), fun j ↦ ?_, fun a b ↦ ?_⟩
      · simp [hmem]
      · rw [hperm.mem_iff, List.mem_cons, hmem]
        grind
      · rw [hs, ht]
        grind
  obtain ⟨t, hnd, hmem, ht⟩ := key (Fin.last n)
  have htI : t ∈ increasingBinaryTrees (n + 1) := by
    refine mem_increasingBinaryTrees.2 ⟨isIncreasing_iff_forall_isParent.2 fun a b hab ↦ ?_,
      (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).2 fun j ↦ by simp [hmem, j.le_last]⟩
    obtain ⟨i, rfl, rfl, -⟩ := (ht a b).1 hab
    exact Fin.le_castSucc_iff.1 (hle i)
  exact ⟨t, htI, funext fun i ↦ (parentFun_eq_iff_isParent htI).2
    ((ht _ _).2 ⟨i, rfl, rfl, Fin.le_last _⟩)⟩

/-- The parent functions of the increasing binary trees labeled by `Fin (n + 1)` are the increasing
(1,2)-trees on `0, 1, …, n`. -/
theorem image_parentFun_increasingBinaryTrees (n : ℕ) :
    parentFun '' increasingBinaryTrees (n + 1) = increasingOneTwoTrees n := by
  ext p
  refine ⟨?_, exists_mem_increasingBinaryTrees_parentFun_eq⟩
  rintro ⟨t, ht, rfl⟩
  exact parentFun_mem_increasingOneTwoTrees ht

/-! ### Flip classes -/

/-- The **flip classes** of the increasing binary trees in which each element of `Fin n` labels
exactly one vertex: the classes of these trees under flip equivalence. -/
abbrev IncreasingFlipClass (n : ℕ) : Type :=
  Quotient ((flipSetoid (Fin n)).comap ((↑) : increasingBinaryTrees n → BinaryTree (Fin n)))

/-- Two trees have the same flip class exactly when they are flip equivalent. -/
@[simp]
theorem IncreasingFlipClass.mk_eq_mk_iff {s t : increasingBinaryTrees n} :
    (⟦s⟧ : IncreasingFlipClass n) = ⟦t⟧ ↔ s.val.FlipEquiv t.val :=
  Quotient.eq.trans flipSetoid_apply

/-- **Flip classes are increasing (1,2)-trees**: forgetting the distinction between left and right
children is a bijection from the flip classes of the increasing binary trees labeled by
`Fin (n + 1)` to the increasing (1,2)-trees on `0, 1, …, n`. -/
noncomputable def flipClassEquivIncreasingOneTwoTrees (n : ℕ) :
    IncreasingFlipClass (n + 1) ≃ increasingOneTwoTrees n :=
  (Quotient.congrRight fun (s t : increasingBinaryTrees (n + 1)) ↦ by
    rw [Setoid.ker_def, Subtype.mk_eq_mk,
      parentFun_eq_parentFun_iff_flipEquiv s.property t.property]
    exact flipSetoid_apply).trans <|
    Setoid.quotientKerEquivOfSurjective
      (fun t : increasingBinaryTrees (n + 1) ↦
        (⟨t.val.parentFun, parentFun_mem_increasingOneTwoTrees t.property⟩ :
          increasingOneTwoTrees n))
      fun ⟨_, hp⟩ ↦
        have ⟨t, ht, h⟩ := exists_mem_increasingBinaryTrees_parentFun_eq hp
        ⟨⟨t, ht⟩, Subtype.ext h⟩

@[simp]
theorem coe_flipClassEquivIncreasingOneTwoTrees_mk (t : increasingBinaryTrees (n + 1)) :
    (flipClassEquivIncreasingOneTwoTrees n ⟦t⟧ : Fin n → Fin (n + 1)) = t.val.parentFun :=
  (rfl)

/-- **Flip classes are counted by the zigzag numbers** (Stanley, EC1, Proposition 1.6.2): there are
`E_n` flip classes of increasing binary trees with `n` vertices. This includes `n = 0`, where the
empty tree is the only one. -/
@[simp]
theorem natCard_increasingFlipClass (n : ℕ) : Nat.card (IncreasingFlipClass n) = zigzag n := by
  cases n with
  | zero =>
    have := (permEquivIncreasingBinaryTrees 0).symm.subsingleton
    rw [Nat.card_of_subsingleton ⟦permEquivIncreasingBinaryTrees 0 1⟧, zigzag_zero]
  | succ n =>
    rw [Nat.card_congr (flipClassEquivIncreasingOneTwoTrees n), Nat.card_eq_finsetCard,
      card_increasingOneTwoTrees]

end TauCeti
