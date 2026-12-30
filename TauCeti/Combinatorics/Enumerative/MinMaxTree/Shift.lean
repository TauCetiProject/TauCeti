/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.MinMaxTree
public import TauCeti.GroupTheory.Perm.ExtremeShift
import Mathlib.Data.Set.Monotone

/-!
# The shifts of the min-max tree of a permutation

Let `σ` be a permutation of `Fin n`, read as the word `σ 0, …, σ (n - 1)`, and let `M(σ)` be its
min-max tree. The letter `σ i` is the least or the greatest element of the set `R` that consists of
`σ i` and the labels of its right subtree in `M(σ)`. The permutation `σ.minMaxShift i`, which
Stanley writes `ψ_i σ`, has at the position `i` the other extreme element of `R`. The remaining
elements of `R` are permuted so that the entries of the word at their positions keep their relative
order, and the letters outside `R` do not change.

These operators relabel the tree and do not change its shape, they are involutions, and they commute
with each other. The permutations obtained from `σ` by applying them repeatedly form the
`M`-equivalence class of `σ`. Stanley computes the `cd`-index of the symmetric group by assigning a
`cd`-word to each of these classes.

## Main definitions

* `Equiv.Perm.minMaxBlock σ i`: the set `R` of the letter `σ i` and the labels of its right subtree
  in the min-max tree of `σ`.
* `Equiv.Perm.minMaxShift σ i`: the permutation `ψ_i σ`.

## Main results

* `Equiv.Perm.apply_mem_minMaxBlock_iff`: the letters in `σ.minMaxBlock i` stand at consecutive
  positions, starting with the position `i`.
* `Equiv.Perm.disjoint_or_minMaxBlock_subset`: two such blocks are disjoint or nested.
* `Equiv.Perm.isLeast_or_isGreatest_minMaxBlock`: the letter `σ i` is an extreme one of its block.
* `Equiv.Perm.apply_mem_lowerBounds_union_upperBounds_minMaxBlock`: the letter of a vertex above the
  vertex `σ i` is a lower or an upper bound of the block of `σ i`.
* `Equiv.Perm.minMaxShift_apply_lt_minMaxShift_apply_iff`: the operator `ψ_i` keeps the order of the
  letters of the block other than `σ i`. By `Equiv.Perm.minMaxShift_apply`,
  `Finset.isGreatest_extremeShift_apply_self` and `Finset.isLeast_extremeShift_apply_self`, it
  replaces the extreme letter `σ i` by the other extreme letter of the block.
* `Equiv.Perm.minMaxTree_ofFn_minMaxShift`, `Equiv.Perm.map_const_minMaxTree_ofFn_minMaxShift`: the
  tree of `ψ_i σ` is a relabeling of the tree of `σ`, so both have the same shape.
* `Equiv.Perm.minMaxShift_minMaxShift`: the operator `ψ_i` is an involution.
* `Equiv.Perm.minMaxShift_comm`: the operators `ψ_i` and `ψ_j` commute.
* `Equiv.Perm.minMaxShift_eq_self_iff`: the permutation `σ` is fixed by `ψ_i` exactly when the
  vertex `σ i` has no right child.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, pp. 58–59.
* G. Hetyei, E. Reiner, *Permutation trees and variation statistics*, European J. Combin. 19 (1998),
  847–866.
* The definitions and the statements follow `rightBlock`, `psi_eq_psiShift_mul`,
  `isExtremeFin_rightBlock`, `minMaxTree_psiShift_mul`, `minMaxTree_psi_shape`,
  `rightBlock_psiShift_mul`, `psi_psi`, `rightBlock_laminar`, `psi_comm`, `psi_leftCommutative`,
  `card_rightBlock`, `IsRelabelling.psi_apply_of_notMem` and `IsRelabelling.psi_apply_self_ne` in
  `EnumerativeCombinatorics/Permutation/CDIndex/PsiOperator.lean`, and `psi` in
  `EnumerativeCombinatorics/Permutation/CDIndex/MinMaxTree.lean`, of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. The proofs of the relabeling of the tree, of the
  involution and of the commutation follow `minMaxTree_psiShift_mul`, `psi_psi` and `psi_comm`.
  There a vertex is found by its label; here it is found by its position, and two sets `R` are
  compared through the intervals of positions which they occupy.
* `Equiv.Perm.apply_mem_lowerBounds_union_upperBounds_minMaxBlock` corresponds to
  `forall_rightBlock_lt_or_gt_of_left` and `forall_rightBlock_lt_or_gt_of_right` in
  `PsiOperator.lean` there, which give strict inequalities for the letters next to the block. Here
  the inequalities are weak, and they hold for all vertices above `σ i`.
-/

public section

open BinaryTree Finset List

namespace Equiv.Perm

variable {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n)

/-- The letter `σ i` and the labels of its right subtree in the min-max tree of the word
`σ 0, …, σ (n - 1)`. -/
def minMaxBlock : Finset (Fin n) :=
  insert (σ i) ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.inorder.toFinset

/-- The block of `σ i` is `σ i` inserted into the set of the labels of its right subtree. -/
theorem minMaxBlock_def :
    σ.minMaxBlock i = insert (σ i)
      ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.inorder.toFinset := (rfl)

/-- The letters in the block of `σ i` are `σ i` and the labels of the right subtree. -/
theorem mem_minMaxBlock_iff {v : Fin n} :
    v ∈ σ.minMaxBlock i ↔ v ∈ σ i ::
      ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.inorder := by
  simp [minMaxBlock]

/-- The letter `σ i` belongs to its block. -/
@[simp]
theorem apply_self_mem_minMaxBlock : σ i ∈ σ.minMaxBlock i := mem_insert_self _ _

/-- The vertex of the min-max tree at the position `i` has the label `σ i`. -/
private theorem getElem_inorderSubtrees_minMaxTree :
    (ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp) =
      node (σ i) ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).left
        ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right := by
  simpa only [inorder_minMaxTree, List.getElem_ofFn] using
    getElem_inorderSubtrees (ofFn σ).minMaxTree (i := i) (by simp)

/-- The vertex of the min-max tree at the position `i`. -/
private theorem node_mem_inorderSubtrees :
    node (σ i) ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).left
      ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right ∈
        (ofFn σ).minMaxTree.inorderSubtrees :=
  σ.getElem_inorderSubtrees_minMaxTree i ▸ getElem_mem _

/-- The letter `σ i` is not a label of its right subtree, and the labels of this subtree are
distinct. -/
private theorem nodup_cons_inorder_right :
    (σ i :: ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.inorder).Nodup := by
  have h := cons_inorder_infix_of_node_mem_inorderSubtrees (σ.node_mem_inorderSubtrees i)
  rw [inorder_minMaxTree] at h
  exact (nodup_ofFn.2 σ.injective).sublist h.sublist

/-- The letters in the block of `σ i` stand at consecutive positions: they are `σ i` and the
following letters, as many as the right subtree has vertices. -/
theorem apply_mem_minMaxBlock_iff :
    σ j ∈ σ.minMaxBlock i ↔ i ≤ j ∧
      (j : ℕ) ≤ i + ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.numNodes := by
  have h := prefix_iff_eq_take.1 <|
    (ofFn σ).minMaxTree.inorder_right_getElem_inorderSubtrees_prefix (i := i) (by simp)
  rw [mem_minMaxBlock_iff, h, List.mem_cons, mem_take_iff_getElem, σ.injective.eq_iff]
  simp only [inorder_minMaxTree, length_inorder, getElem_drop, List.getElem_ofFn,
    σ.injective.eq_iff, length_drop, length_ofFn, lt_min_iff, Fin.ext_iff, Fin.le_def]
  constructor
  · rintro (h | ⟨k, hk, h⟩) <;> omega
  · rintro ⟨h₁, h₂⟩
    refine h₁.eq_or_lt.imp Eq.symm fun h ↦ ⟨j - (i + 1), ?_, ?_⟩ <;> omega

/-- For `i < j`, the blocks of `σ i` and `σ j` are disjoint, or the second one is contained in the
first one. -/
theorem disjoint_or_minMaxBlock_subset {i j : Fin n} (hij : i < j) :
    _root_.Disjoint (σ.minMaxBlock i) (σ.minMaxBlock j) ∨ σ.minMaxBlock j ⊆ σ.minMaxBlock i := by
  refine ((ofFn σ).minMaxTree.add_numNodes_right_getElem_inorderSubtrees_lt_or_le
    (Fin.lt_def.1 hij) (by simp)).imp
      (fun h ↦ Finset.disjoint_left.2 fun v hv hv' ↦ ?_) fun h v hv ↦ ?_ <;>
  obtain ⟨k, rfl⟩ := σ.surjective v <;>
  simp only [apply_mem_minMaxBlock_iff, Fin.le_def] at * <;>
  omega

/-- The letter `σ i` is the least or the greatest letter of its block. -/
theorem isLeast_or_isGreatest_minMaxBlock :
    IsLeast (σ.minMaxBlock i : Set (Fin n)) (σ i) ∨
      IsGreatest (σ.minMaxBlock i : Set (Fin n)) (σ i) := by
  refine (forall_lt_and_le_or_forall_gt_and_ge_of_node_mem_inorderSubtrees_minMaxTree
    (σ.node_mem_inorderSubtrees i)).imp (fun h ↦ ⟨by simp, fun v hv ↦ ?_⟩)
      fun h ↦ ⟨by simp, fun v hv ↦ ?_⟩ <;>
  obtain rfl | hv := List.mem_cons.1 ((σ.mem_minMaxBlock_iff i).1 hv)
  exacts [le_rfl, h.2 v hv, le_rfl, h.2 v hv]

/-- If the vertex `σ i` of the min-max tree of `σ` lies below the vertex `σ j`, then `σ j` is a
lower or an upper bound of the block of `σ i`. -/
theorem apply_mem_lowerBounds_union_upperBounds_minMaxBlock {i j : Fin n}
    (h : (ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp) ∈
        ((ofFn σ).minMaxTree.inorderSubtrees[(j : ℕ)]'(by simp)).left.inorderSubtrees ∨
      (ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp) ∈
        ((ofFn σ).minMaxTree.inorderSubtrees[(j : ℕ)]'(by simp)).right.inorderSubtrees) :
    σ j ∈ lowerBounds (σ.minMaxBlock i : Set (Fin n)) ∪ upperBounds (σ.minMaxBlock i) := by
  have hmem {t : BinaryTree (Fin n)}
      (ht : (ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp) ∈ t.inorderSubtrees) :
      ∀ v ∈ σ.minMaxBlock i, v ∈ t.inorder := fun v hv ↦ by
    rw [getElem_inorderSubtrees_minMaxTree] at ht
    exact (cons_inorder_infix_of_node_mem_inorderSubtrees ht).subset
      ((σ.mem_minMaxBlock_iff i).1 hv)
  have hsub v (hv : v ∈ σ.minMaxBlock i) := h.imp (hmem · v hv) (hmem · v hv)
  exact (forall_lt_and_le_or_forall_gt_and_ge_of_node_mem_inorderSubtrees_minMaxTree
    (σ.node_mem_inorderSubtrees j)).imp
      (fun h v hv ↦ (hsub v hv).elim (fun hv ↦ (h.1 v hv).le) (h.2 v))
      fun h v hv ↦ (hsub v hv).elim (fun hv ↦ (h.1 v hv).le) (h.2 v)

/-- The operator `ψ_i`. The letter `σ i` is the least or the greatest element of its block
`σ.minMaxBlock i`. The operator puts the other extreme element of the block at the position `i`, and
it permutes the other letters of the block so that they keep their relative order. -/
def minMaxShift : Perm (Fin n) := (σ.minMaxBlock i).extremeShift (σ i) * σ

/-- The permutation `ψ_i σ` is the product of the shift of the block of `σ i` and `σ`. -/
theorem minMaxShift_def :
    σ.minMaxShift i = (σ.minMaxBlock i).extremeShift (σ i) * σ := (rfl)

/-- The word of `ψ_i σ` is obtained from the word of `σ` by relabeling its letters. -/
theorem minMaxShift_apply :
    σ.minMaxShift i j = (σ.minMaxBlock i).extremeShift (σ i) (σ j) := (rfl)

/-- The operator `ψ_i` does not change the letters outside the block of `σ i`. -/
theorem minMaxShift_apply_of_notMem {σ : Perm (Fin n)} {i j : Fin n} (h : σ j ∉ σ.minMaxBlock i) :
    σ.minMaxShift i j = σ j := by
  rw [minMaxShift_apply, extremeShift_apply_of_notMem h]

/-- The operator `ψ_i` does not change the letters before the position `i`. -/
theorem minMaxShift_apply_of_lt {σ : Perm (Fin n)} {i j : Fin n} (h : j < i) :
    σ.minMaxShift i j = σ j :=
  minMaxShift_apply_of_notMem fun hj ↦ h.not_ge ((σ.apply_mem_minMaxBlock_iff i j).1 hj).1

/-- The operator `ψ_i` permutes the letters in the block of `σ i`. -/
@[simp]
theorem minMaxShift_apply_mem_minMaxBlock_iff :
    σ.minMaxShift i j ∈ σ.minMaxBlock i ↔ σ j ∈ σ.minMaxBlock i := by
  rw [minMaxShift_apply, extremeShift_apply_mem_iff]

/-- The operator `ψ_i` keeps the relative order of the letters in the block of `σ i` other than
`σ i`. -/
theorem minMaxShift_apply_lt_minMaxShift_apply_iff {σ : Perm (Fin n)} {i j k : Fin n}
    (hj : σ j ∈ σ.minMaxBlock i) (hk : σ k ∈ σ.minMaxBlock i) (hji : j ≠ i) (hki : k ≠ i) :
    σ.minMaxShift i j < σ.minMaxShift i k ↔ σ j < σ k := by
  simp only [minMaxShift_apply]
  exact (strictMonoOn_extremeShift (σ.isLeast_or_isGreatest_minMaxBlock i)).lt_iff_lt
    ⟨hj, σ.injective.ne hji⟩ ⟨hk, σ.injective.ne hki⟩

/-- The min-max tree of `ψ_i σ` is a relabeling of the min-max tree of `σ`. -/
theorem minMaxTree_ofFn_minMaxShift :
    (ofFn (σ.minMaxShift i)).minMaxTree =
      (ofFn σ).minMaxTree.map ((σ.minMaxBlock i).extremeShift (σ i)) := by
  have hext := σ.isLeast_or_isGreatest_minMaxBlock i
  have hmem {v : Fin n} (hv : v ∈
      ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.inorder) :
      v ∈ σ.minMaxBlock i := (σ.mem_minMaxBlock_iff i).2 (mem_cons_of_mem _ hv)
  have hword : ofFn (σ.minMaxShift i) =
      (ofFn σ).map ((σ.minMaxBlock i).extremeShift (σ i)) := by
    rw [map_ofFn, minMaxShift_def, coe_mul]
  rw [hword]
  refine minMaxTree_map_perm_of_node_mem_inorderSubtrees (nodup_ofFn.2 σ.injective)
    (σ.node_mem_inorderSubtrees i)
    (fun v hv ↦ extremeShift_apply_of_notMem (mt (σ.mem_minMaxBlock_iff i).1 hv))
    (.inl ((strictMonoOn_extremeShift hext).mono fun v hv ↦ ⟨hmem hv, ?_⟩)) ?_
  · rintro rfl
    exact (nodup_cons.1 (σ.nodup_cons_inorder_right i)).1 hv
  · exact hext.symm.imp
      (fun h v hv ↦ (isLeast_extremeShift_apply_self h).2 (extremeShift_apply_mem_iff.2 (hmem hv)))
      fun h v hv ↦ (isGreatest_extremeShift_apply_self h).2 (extremeShift_apply_mem_iff.2 (hmem hv))

/-- The operator `ψ_i` does not change the shape of the min-max tree. -/
theorem map_const_minMaxTree_ofFn_minMaxShift {β : Type*} (b : β) :
    (ofFn (σ.minMaxShift i)).minMaxTree.map (fun _ ↦ b) =
      (ofFn σ).minMaxTree.map fun _ ↦ b := by
  rw [minMaxTree_ofFn_minMaxShift, ← BinaryTree.comp_map, Function.comp_def]

/-- The blocks of `ψ_i σ` are obtained from those of `σ` by relabeling. -/
theorem minMaxBlock_minMaxShift :
    (σ.minMaxShift i).minMaxBlock j =
      (σ.minMaxBlock j).map ((σ.minMaxBlock i).extremeShift (σ i)).toEmbedding := by
  ext v
  simp only [mem_minMaxBlock_iff, minMaxTree_ofFn_minMaxShift, inorderSubtrees_map,
    List.getElem_map, right_map, inorder_map, minMaxShift_apply, ← List.map_cons, Finset.mem_map,
    List.mem_map, coe_toEmbedding]

/-- The operator `ψ_i` does not change the block at the position `i`. -/
@[simp]
theorem minMaxBlock_minMaxShift_self : (σ.minMaxShift i).minMaxBlock i = σ.minMaxBlock i := by
  rw [minMaxBlock_minMaxShift, map_extremeShift_self]

/-- The operators `ψ_i` are involutions. -/
@[simp]
theorem minMaxShift_minMaxShift : (σ.minMaxShift i).minMaxShift i = σ := by
  rw [minMaxShift_def, minMaxBlock_minMaxShift_self, minMaxShift_apply,
    extremeShift_extremeShift_apply_self (σ.isLeast_or_isGreatest_minMaxBlock i), minMaxShift_def,
    inv_mul_cancel_left]

/-- The number of letters in the block of `σ i` is one more than the size of the right subtree. -/
theorem card_minMaxBlock :
    #(σ.minMaxBlock i) =
      ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.numNodes + 1 := by
  have h : σ.minMaxBlock i = (σ i ::
      ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.inorder).toFinset :=
    by rw [minMaxBlock, toFinset_cons]
  rw [h, toFinset_card_of_nodup (σ.nodup_cons_inorder_right i), length_cons, length_inorder]

/-- The permutation `σ` is fixed by `ψ_i` exactly when the vertex `σ i` has no right child. -/
theorem minMaxShift_eq_self_iff :
    σ.minMaxShift i = σ ↔
      ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right = .nil := by
  rw [minMaxShift_def, mul_eq_right, extremeShift_eq_one_iff, card_minMaxBlock,
    ← numNodes_eq_zero_iff]
  omega

/-- The operator `ψ_i` fixes a letter in the block of `σ i` exactly when it fixes `σ`. -/
theorem minMaxShift_apply_eq_self_iff {σ : Perm (Fin n)} {i j : Fin n}
    (h : σ j ∈ σ.minMaxBlock i) : σ.minMaxShift i j = σ j ↔ σ.minMaxShift i = σ := by
  rw [minMaxShift_apply, extremeShift_apply_eq_self_iff h, minMaxShift_def, mul_eq_right,
    extremeShift_eq_one_iff]

/-- The operators `ψ_i` and `ψ_j` commute. -/
theorem minMaxShift_comm :
    (σ.minMaxShift i).minMaxShift j = (σ.minMaxShift j).minMaxShift i := by
  wlog hij : i < j generalizing i j
  · obtain rfl | h := eq_or_ne i j
    · rfl
    · exact (this j i (lt_of_le_of_ne (not_lt.1 hij) h.symm)).symm
  have hblock := σ.disjoint_or_minMaxBlock_subset hij
  have hi : σ i ∉ σ.minMaxBlock j := fun h ↦
    hij.not_ge ((σ.apply_mem_minMaxBlock_iff j i).1 h).1
  have hmap : (σ.minMaxShift j).minMaxBlock i = σ.minMaxBlock i := by
    rw [minMaxBlock_minMaxShift]
    refine map_eq_of_subset fun w hw ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
    by_cases hv' : v ∈ σ.minMaxBlock j
    · refine hblock.elim (fun h ↦ absurd hv' (Finset.disjoint_left.1 h hv)) fun h ↦ ?_
      exact h (extremeShift_apply_mem_iff.2 hv')
    · rwa [coe_toEmbedding, extremeShift_apply_of_notMem hv']
  have hmono : StrictMonoOn ((σ.minMaxBlock i).extremeShift (σ i)) (σ.minMaxBlock j) := by
    obtain h | h := hblock
    · exact strictMonoOn_id.congr fun v hv ↦
        (extremeShift_apply_of_notMem (Finset.disjoint_right.1 h hv)).symm
    · exact (strictMonoOn_extremeShift (σ.isLeast_or_isGreatest_minMaxBlock i)).mono
        fun v hv ↦ ⟨h hv, fun h' ↦ hi (h' ▸ hv)⟩
  -- Both sides are the product of the two shifts for `σ`.
  rw [minMaxShift_def (σ.minMaxShift i), minMaxBlock_minMaxShift, minMaxShift_apply,
    extremeShift_map hmono (σ.apply_self_mem_minMaxBlock j), permCongr_eq_mul,
    minMaxShift_def (σ.minMaxShift j),
    hmap, minMaxShift_apply_of_notMem hi, minMaxShift_def, minMaxShift_def]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- The operators `ψ_i` commute, so they can be folded over a multiset of positions. -/
instance : RightCommutative (minMaxShift (n := n)) := ⟨minMaxShift_comm⟩

end Equiv.Perm
