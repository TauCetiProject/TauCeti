/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.MinMaxTree.Equivalence

/-!
# The descents of the shifts of a permutation

Let `σ` be a permutation of `Fin n` and let `M(σ)` be its min-max tree. The operator `ψ_i`
(`Equiv.Perm.minMaxShift`) moves the letter `σ i` to the other end of the set that consists of `σ i`
and the labels of its right subtree in `M(σ)`. This file determines the descent set of `ψ_i σ`, with
positions counted from `0`:

* if the vertex `σ i` has only a right child, then the descent sets of `ψ_i σ` and `σ` differ
  exactly in `i`;
* if it has two children, then they differ exactly in `i - 1` and `i`. By
  `Function.Injective.sub_one_mem_descentSet_iff_of_left_getElem_inorderSubtrees_ne_nil`, each of
  the two descent sets contains exactly one of these positions.

A vertex without a right child has no child at all, and then `ψ_i σ = σ` by
`Equiv.Perm.minMaxShift_eq_self_iff`. So applying the operators `ψ_i` to `σ` replaces the descent
set in a way that depends only on the shape of `M(σ)`. Under the substitution `c ↦ a + b`,
`d ↦ a b + b a`, a vertex with one child corresponds to a letter `c` and a vertex with two children
to a letter `d` in the `cd`-word of the tree.

If `ψ_i` does not fix `σ`, then it changes whether `i` is a descent, and it does not change which
positions after `i` are descents. So a permutation is determined, among the permutations
M-equivalent to it, by its descent set.

## Main results

* `Equiv.Perm.descentSet_minMaxShift_of_left_eq_nil_of_right_ne_nil`: the descent set of `ψ_i σ` if
  the vertex `σ i` has only a right child.
* `Equiv.Perm.descentSet_minMaxShift_of_left_ne_nil`: the descent set of `ψ_i σ` if the vertex `σ i`
  has two children.
* `Equiv.Perm.MinMaxEquiv.descentSet_inj`: two M-equivalent permutations with the same descent
  set are equal. `Equiv.Perm.injOn_descentSubset_minMaxEquiv` is this statement on the whole class,
  with the descents counted from `1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, pp. 58–59.
* G. Hetyei, E. Reiner, *Permutation trees and variation statistics*, European J. Combin. 19 (1998),
  847–866.
* The statements follow `descentSet_psi_of_right` and `descentSet_psi_of_two`, and the case
  distinction in the proof follows `psiShift_lt_iff`, in
  `EnumerativeCombinatorics/Permutation/CDIndex/PsiOperator.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. There descents are counted from `1`, and the change of
  the descent `i - 1` at a vertex with two children is computed directly; here it follows from the
  fact that exactly one of `i - 1` and `i` is a descent.
* `MinMaxEquiv.descentSet_inj` and `injOn_descentSubset_minMaxEquiv` are the statement of
  `injOn_descentSet_mClass` in `EnumerativeCombinatorics/Permutation/CDIndex/MEquivalence.lean`
  there. That file proves it by counting, and here it follows from the last position at which an
  operator is applied.
-/

public section

open BinaryTree Finset List TauCeti

open scoped symmDiff

namespace Equiv.Perm

variable {n : ℕ} (σ : Perm (Fin n)) {i : Fin n}

/-- The operator `ψ_i` does not change whether a position `j ≠ i` is a descent, unless `j = i - 1`
and the vertex `σ i` of the min-max tree of `σ` has a left child. -/
theorem mem_descentSet_minMaxShift_iff_of_ne {j : ℕ} (hji : j ≠ i)
    (hleft : j + 1 = i → ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).left = .nil) :
    j ∈ descentSet (σ.minMaxShift i) ↔ j ∈ descentSet σ := by
  by_cases hj : j + 1 < n
  swap
  · simp only [mem_descentSet, hj, IsEmpty.exists_iff]
  lift j to Fin n using by omega
  obtain ⟨k, hk⟩ : ∃ k : Fin n, (k : ℕ) = j + 1 := ⟨⟨j + 1, hj⟩, rfl⟩
  rw [mem_descentSet_iff_lt hk, mem_descentSet_iff_lt hk, minMaxShift_apply, minMaxShift_apply]
  have hblock := σ.apply_mem_minMaxBlock_iff i
  by_cases hjV : σ j ∈ σ.minMaxBlock i
  · -- The letter `σ j` is one of the letters of the block that keep their order.
    have hij : i < j := by
      rw [hblock] at hjV
      omega
    refine (strictMonoOn_extremeShift <| σ.isLeast_or_isGreatest_minMaxBlock i).extremeShift_union
      |>.lt_iff_lt ?_ (.inl ⟨hjV, σ.injective.ne hij.ne'⟩)
    by_cases hkV : σ k ∈ σ.minMaxBlock i
    · exact .inl ⟨hkV, σ.injective.ne (by omega)⟩
    · -- The block ends at the position `j`.
      refine .inr ⟨σ.apply_mem_lowerBounds_union_upperBounds_minMaxBlock ?_, hkV⟩
      refine .inl <| getElem_mem_inorderSubtrees_left_getElem _ (by simp) (by simp) ?_
      rw [hblock] at hjV hkV
      omega
  by_cases hkV : σ k ∈ σ.minMaxBlock i
  · -- The block begins at the position `k`.
    obtain rfl : k = i := by
      rw [hblock] at hjV hkV
      omega
    refine (Set.strictMonoOn_singleton _).extremeShift_union.lt_iff_lt (.inl rfl)
      (.inr ⟨σ.apply_mem_lowerBounds_union_upperBounds_minMaxBlock ?_, hjV⟩)
    refine .inr <| getElem_mem_inorderSubtrees_right_getElem _ (by simp) ?_
    rw [hleft hk.symm, numNodes, hk]
  · rw [extremeShift_apply_of_notMem hjV, extremeShift_apply_of_notMem hkV]

/-- If the vertex `σ i` of the min-max tree of `σ` has a right child, then the operator `ψ_i`
changes whether `i` is a descent. -/
theorem self_mem_descentSet_minMaxShift_iff
    (h : ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right ≠ .nil) :
    (i : ℕ) ∈ descentSet (σ.minMaxShift i) ↔ (i : ℕ) ∉ descentSet σ := by
  have hpos : 0 < ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right.numNodes := by
    rwa [← length_inorder, length_pos_iff, ne_eq, inorder_eq_nil_iff]
  have hlt := (ofFn σ).minMaxTree.add_numNodes_right_getElem_inorderSubtrees_lt (i := i) (by simp)
  simp only [numNodes_minMaxTree, length_ofFn] at hlt
  obtain ⟨k, hk⟩ : ∃ k : Fin n, (k : ℕ) = i + 1 := ⟨⟨i + 1, by omega⟩, rfl⟩
  have hki : σ k ≠ σ i := σ.injective.ne (by omega)
  rw [mem_descentSet_iff_lt hk, mem_descentSet_iff_lt hk, not_lt, hki.symm.le_iff_lt,
    minMaxShift_apply, minMaxShift_apply]
  refine extremeShift_apply_lt_extremeShift_apply_self_iff
    (σ.isLeast_or_isGreatest_minMaxBlock i) ?_
  rw [apply_mem_minMaxBlock_iff]
  omega

/-- **The descents of `ψ_i σ`, one child**: if the vertex `σ i` of the min-max tree of `σ` has only
a right child, then the descent sets of `ψ_i σ` and `σ` differ exactly in the position `i`. -/
theorem descentSet_minMaxShift_of_left_eq_nil_of_right_ne_nil
    (hl : ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).left = .nil)
    (hr : ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).right ≠ .nil) :
    descentSet (σ.minMaxShift i) = descentSet σ ∆ {(i : ℕ)} := by
  ext j
  rw [Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj
    simp [σ.self_mem_descentSet_minMaxShift_iff hr, -mem_descentSet]
  · simp [σ.mem_descentSet_minMaxShift_iff_of_ne hj fun _ ↦ hl, hj, -mem_descentSet]

/-- **The descents of `ψ_i σ`, two children**: if the vertex `σ i` of the min-max tree of `σ` has
two children, then the descent sets of `ψ_i σ` and `σ` differ exactly in the positions `i - 1` and
`i`. It is enough to ask for a left child, by
`List.left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil`. -/
theorem descentSet_minMaxShift_of_left_ne_nil
    (h : ((ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp)).left ≠ .nil) :
    descentSet (σ.minMaxShift i) = descentSet σ ∆ {(i : ℕ) - 1, (i : ℕ)} := by
  have hi := σ.self_mem_descentSet_minMaxShift_iff <|
    mt (left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil (getElem_mem _)) h
  -- Exactly one of `i - 1` and `i` is a descent, for `σ` and for `ψ_i σ`.
  have hσ := σ.injective.sub_one_mem_descentSet_iff_of_left_getElem_inorderSubtrees_ne_nil h
  have hψ := (σ.minMaxShift i).injective
    |>.sub_one_mem_descentSet_iff_of_left_getElem_inorderSubtrees_ne_nil (i := i) <| by
      simpa only [minMaxTree_ofFn_minMaxShift, inorderSubtrees_map, List.getElem_map, left_map,
        ne_eq, ← inorder_eq_nil_iff, inorder_map, List.map_eq_nil_iff] using h
  ext j
  rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hj : j = i
  · subst hj
    tauto
  by_cases hj' : j = i - 1
  · subst hj'
    tauto
  · have := σ.mem_descentSet_minMaxShift_iff_of_ne hj fun h ↦ absurd h (by omega)
    tauto

/-! ### Descents in an M-equivalence class -/

variable {σ} {τ : Perm (Fin n)} {S : Finset (Fin n)}

/-- If neither `j` nor `j + 1` is one of the positions in `S`, then the operators for these
positions do not change whether `j` is a descent. -/
theorem mem_descentSet_minMaxShifts_iff_of_forall_ne {j : ℕ}
    (h : ∀ i ∈ S, j ≠ i ∧ j + 1 ≠ i) :
    j ∈ descentSet (σ.minMaxShifts S) ↔ j ∈ descentSet σ :=
  minMaxShifts_induction (p := fun τ ↦ j ∈ descentSet τ ↔ j ∈ descentSet σ) .rfl
    fun i hi τ hτ ↦ (τ.mem_descentSet_minMaxShift_iff_of_ne (h i hi).1 fun hj ↦
      absurd hj (h i hi).2).trans hτ

/-- **Descents separate the permutations in an M-equivalence class**: two M-equivalent permutations
have the same descent set only if they are equal. -/
theorem MinMaxEquiv.descentSet_inj (h : σ.MinMaxEquiv τ) :
    descentSet σ = descentSet τ ↔ σ = τ := by
  refine ⟨fun hD ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨S, rfl⟩ := minMaxEquiv_def.1 h
  clear h
  induction S using Finset.induction_on_max with
  | empty => rw [minMaxShifts_empty]
  | insert i S hi ih =>
    -- The operator for the last position `i` fixes the permutation: otherwise it would change
    -- whether `i` is a descent, and the operators for the earlier positions do not.
    have hS := mem_descentSet_minMaxShifts_iff_of_forall_ne (σ := σ) (S := S) (j := i)
      fun k hk ↦ by have := hi k hk; omega
    rw [minMaxShifts_insert _ fun h ↦ (hi i h).false] at hD ⊢
    have hfix : (σ.minMaxShifts S).minMaxShift i = σ.minMaxShifts S := by
      refine (minMaxShift_eq_self_iff _ _).2 <| by_contra fun hr ↦ ?_
      have := self_mem_descentSet_minMaxShift_iff _ hr
      rw [← hD, hS] at this
      exact iff_not_self this
    rw [hfix] at hD ⊢
    exact ih hD

/-- Different permutations in an M-equivalence class have different descent sets, with positions
counted from `1`. -/
theorem injOn_descentSubset_minMaxEquiv (σ : Perm (Fin n)) :
    Set.InjOn (fun τ : Perm (Fin n) ↦ descentSubset τ) {τ | σ.MinMaxEquiv τ} := by
  intro τ hτ υ hυ h
  exact (MinMaxEquiv.descentSet_inj (hτ.symm.trans hυ)).1 <|
    descentSubset_eq_iff_descentSet_eq.1 h

end Equiv.Perm
