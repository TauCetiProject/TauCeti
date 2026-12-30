/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Combinatorics.Enumerative.MinMaxTree.Shift
import Mathlib.Data.Fintype.Fin
import TauCeti.Data.Finset.Basic

/-!
# M-equivalence of permutations

The operators `ψ_i` on the permutations of `Fin n` (`Equiv.Perm.minMaxShift`) are commuting
involutions which relabel the min-max tree of a permutation and keep its shape. Two permutations are
M-equivalent if a finite sequence of these operators leads from one to the other. As the operators
are commuting involutions, a sequence of them only matters through the finite set of the positions
`i` which occur an odd number of times.

The operator `ψ_i` fixes `σ` exactly when the vertex of the min-max tree at the position `i` has no
child, and the other operators act independently of each other. So the class of `σ` has `2 ^ ι(σ)`
elements, where `ι(σ)` is the number of vertices with at least one child. Stanley attaches a
`cd`-word with `ι(σ)` letters to each class, and the `2 ^ ι(σ)` words in `a` and `b` in the
expansion of this `cd`-word are those of the descent sets of the permutations in the class.

## Main definitions

* `Equiv.Perm.minMaxShifts σ S`: the permutation obtained from `σ` by applying the operators `ψ_i`
  for all positions `i` in the finite set `S`.
* `Equiv.Perm.MinMaxEquiv σ τ`: the permutations `σ` and `τ` are M-equivalent.
* `Equiv.Perm.minMaxSetoid n`: M-equivalence as a setoid.

## Main results

* `Equiv.Perm.minMaxShifts_minMaxShifts`: applying the operators for `S` and then those for `T`
  amounts to applying those for the symmetric difference of `S` and `T`.
* `Equiv.Perm.minMaxShifts_eq_minMaxShifts_iff`: two sets of positions give the same permutation
  exactly when they contain the same positions `i` for which `ψ_i` does not fix `σ`.
* `Equiv.Perm.minMaxEquiv_iff_reflTransGen`: M-equivalence through finite sequences of operators.
* `Equiv.Perm.MinMaxEquiv.map_const_minMaxTree_ofFn_eq`: the min-max trees of M-equivalent
  permutations have the same shape.
* `Equiv.Perm.filter_minMaxEquiv_eq_image`, `Equiv.Perm.injOn_minMaxShifts`: the class of `σ` is
  parametrized, without repetition, by the sets of positions `i` for which `ψ_i` does not fix `σ`.
* `Equiv.Perm.card_filter_minMaxEquiv`: the class of `σ` has `2 ^ ι(σ)` elements.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, pp. 58–59.
* G. Hetyei, E. Reiner, *Permutation trees and variation statistics*, European J. Combin. 19 (1998),
  847–866.
* `minMaxShifts` and its rules follow `psiFold`, `psiFold_empty`, `psiFold_insert`, `psi_psiFold`
  and `psiFold_psiFold` in `EnumerativeCombinatorics/Permutation/CDIndex/PsiOperator.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. `minMaxShifts_apply_of_forall_lt`,
  `minMaxShifts_eq_minMaxShifts_iff`, `injOn_minMaxShifts`, `filter_minMaxEquiv_eq_image` and
  `card_filter_minMaxEquiv` follow `psiFold_apply_of_forall_notMem`, `psiFold_injOn`,
  `mClass_eq_image_psiFold` and `card_mClass` there, and `MinMaxEquiv`, `minMaxEquiv_minMaxShifts`
  and `minMaxEquiv_iff_reflTransGen` follow `mClass`, `psiFold_mem_mClass` and
  `mem_mClass_iff_reflTransGen`. That development defines a class by sequences of operators and here
  it is defined by sets of positions; it proves injectivity at a position with a largest block and
  here the least position is used.
-/

public section

open BinaryTree Finset List

open scoped symmDiff

namespace Equiv.Perm

variable {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) (S T : Finset (Fin n))

/-! ### Applying the operators for a set of positions -/

/-- The permutation obtained from `σ` by applying the operators `ψ_i` for all `i` in the finite set
`S`. The order does not matter, because these operators commute. -/
def minMaxShifts : Perm (Fin n) := S.val.foldl minMaxShift σ

/-- The operators for the positions in `S` are applied one after the other. -/
theorem minMaxShifts_def : σ.minMaxShifts S = S.val.foldl minMaxShift σ := (rfl)

@[simp]
theorem minMaxShifts_empty : σ.minMaxShifts ∅ = σ := by
  rw [minMaxShifts_def, empty_val, Multiset.foldl_zero]

@[simp]
theorem minMaxShifts_singleton : σ.minMaxShifts {i} = σ.minMaxShift i := by
  rw [minMaxShifts_def, singleton_val, Multiset.foldl_swap, Multiset.foldr_singleton]

variable {σ S} in
/-- A property of `σ` that is kept by the operators `ψ_i` for the positions `i` in `S` also holds
after applying all of them. -/
theorem minMaxShifts_induction {p : Perm (Fin n) → Prop} (base : p σ)
    (step : ∀ i ∈ S, ∀ τ, p τ → p (τ.minMaxShift i)) : p (σ.minMaxShifts S) := by
  rw [minMaxShifts_def]
  exact Multiset.foldl_induction' _ _ (· ∈ S) p _ (fun i τ hi ↦ step i hi τ) base fun _ ↦ id

variable {S i} in
/-- If `i ∉ S`, then the operators for `insert i S` are those for `S`, followed by `ψ_i`. -/
theorem minMaxShifts_insert (h : i ∉ S) :
    σ.minMaxShifts (insert i S) = (σ.minMaxShifts S).minMaxShift i := by
  rw [minMaxShifts_def, insert_val_of_notMem h, Multiset.foldl_swap, Multiset.foldr_cons,
    ← Multiset.foldl_swap, ← minMaxShifts_def]

/-- Applying `ψ_i` after the operators for the positions in `S` adds `i` to the set `S` or removes
it. -/
@[simp]
theorem minMaxShift_minMaxShifts :
    (σ.minMaxShifts S).minMaxShift i = σ.minMaxShifts (S ∆ {i}) := by
  rw [symmDiff_singleton]
  split_ifs with h
  · nth_rw 1 [← insert_erase h]
    rw [minMaxShifts_insert _ (notMem_erase i S), minMaxShift_minMaxShift]
  · rw [minMaxShifts_insert _ h]

/-- **The operators `ψ_i` compose by symmetric difference** of sets of positions. -/
@[simp]
theorem minMaxShifts_minMaxShifts :
    (σ.minMaxShifts S).minMaxShifts T = σ.minMaxShifts (S ∆ T) := by
  induction T using Finset.induction_on with
  | empty => rw [minMaxShifts_empty, ← bot_eq_empty, symmDiff_bot]
  | insert i T h ih =>
    rw [minMaxShifts_insert _ h, ih, minMaxShift_minMaxShifts, symmDiff_assoc, symmDiff_singleton,
      ite_eq_right h]

/-- Applying `ψ_i` before the operators for the positions in `S` adds `i` to the set `S` or removes
it. -/
@[simp]
theorem minMaxShifts_minMaxShift :
    (σ.minMaxShift i).minMaxShifts S = σ.minMaxShifts ({i} ∆ S) := by
  rw [← minMaxShifts_singleton, minMaxShifts_minMaxShifts]

/-- Applying operators `ψ_i` does not change the shape of the min-max tree. -/
theorem map_const_minMaxTree_ofFn_minMaxShifts {β : Type*} (b : β) :
    (ofFn (σ.minMaxShifts S)).minMaxTree.map (fun _ ↦ b) =
      (ofFn σ).minMaxTree.map fun _ ↦ b :=
  minMaxShifts_induction
    (p := fun τ ↦ (ofFn τ).minMaxTree.map (fun _ ↦ b) = (ofFn σ).minMaxTree.map fun _ ↦ b) rfl
    fun i _ τ h ↦ (map_const_minMaxTree_ofFn_minMaxShift τ i b).trans h

variable {σ S T}

/-- The operators for the positions in `S` do not change the letters before all of these
positions. -/
theorem minMaxShifts_apply_of_forall_lt {j : Fin n} (h : ∀ i ∈ S, j < i) :
    σ.minMaxShifts S j = σ j :=
  minMaxShifts_induction (p := (· j = σ j)) rfl
    fun i hi _ hτ ↦ (minMaxShift_apply_of_lt (h i hi)).trans hτ

/-- The operators for the positions in `S` fix `σ` exactly when each of them does. -/
theorem minMaxShifts_eq_self_iff : σ.minMaxShifts S = σ ↔ ∀ i ∈ S, σ.minMaxShift i = σ := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert i S hi ih =>
    rw [minMaxShifts_insert _ fun h ↦ (hi i h).false, forall_mem_insert, ← ih]
    refine ⟨fun h ↦ ?_, fun ⟨h, hS⟩ ↦ by rw [hS, h]⟩
    -- The operators for `S` do not change the letter at the position `i`, so neither does `ψ_i`.
    have hfix : (σ.minMaxShifts S).minMaxShift i = σ.minMaxShifts S :=
      (minMaxShift_apply_eq_self_iff (apply_self_mem_minMaxBlock _ i)).1 <| by
        rw [h, minMaxShifts_apply_of_forall_lt hi]
    have hS : σ.minMaxShifts S = σ := hfix.symm.trans h
    exact ⟨by rwa [hS] at h, hS⟩

/-- The operators for two sets of positions give the same permutation exactly when the two sets
contain the same positions `i` for which `ψ_i` does not fix `σ`. By
`Equiv.Perm.minMaxShift_eq_self_iff`, these are the positions of the vertices of the min-max tree
with a right child. -/
theorem minMaxShifts_eq_minMaxShifts_iff :
    σ.minMaxShifts S = σ.minMaxShifts T ↔ ∀ i, σ.minMaxShift i ≠ σ → (i ∈ S ↔ i ∈ T) := by
  have h : σ.minMaxShifts S = σ.minMaxShifts T ↔ σ.minMaxShifts (S ∆ T) = σ := by
    have hT : Function.Involutive fun τ : Perm (Fin n) ↦ τ.minMaxShifts T := fun τ ↦ by simp
    rw [← minMaxShifts_minMaxShifts]
    exact hT.eq_iff.symm
  rw [h, minMaxShifts_eq_self_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mem_symmDiff]
  tauto

/-- Different sets of positions `i` for which `ψ_i` does not fix `σ` give different
permutations. -/
theorem injOn_minMaxShifts (σ : Perm (Fin n)) :
    Set.InjOn σ.minMaxShifts (powerset {i | σ.minMaxShift i ≠ σ} : Finset (Finset (Fin n))) := by
  intro S hS T hT h
  rw [mem_coe, mem_powerset] at hS hT
  ext i
  have := minMaxShifts_eq_minMaxShifts_iff.1 h i
  grind

/-! ### M-equivalence -/

variable {τ υ : Perm (Fin n)}

/-- Two permutations of `Fin n` are **M-equivalent** if one is obtained from the other by applying
the operators `ψ_i` for the positions `i` in some set. By
`Equiv.Perm.minMaxEquiv_iff_reflTransGen`, this means that a finite sequence of operators `ψ_i`
leads from one to the other. -/
def MinMaxEquiv (σ τ : Perm (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), σ.minMaxShifts S = τ

theorem minMaxEquiv_def : σ.MinMaxEquiv τ ↔ ∃ S : Finset (Fin n), σ.minMaxShifts S = τ := Iff.rfl

instance : DecidableRel (MinMaxEquiv (n := n)) := fun _ _ ↦
  decidable_of_iff _ minMaxEquiv_def.symm

/-- Applying operators `ψ_i` to a permutation gives an M-equivalent one. -/
@[simp]
theorem minMaxEquiv_minMaxShifts (σ : Perm (Fin n)) (S : Finset (Fin n)) :
    σ.MinMaxEquiv (σ.minMaxShifts S) := ⟨S, rfl⟩

/-- Applying an operator `ψ_i` to a permutation gives an M-equivalent one. -/
@[simp]
theorem minMaxEquiv_minMaxShift (σ : Perm (Fin n)) (i : Fin n) :
    σ.MinMaxEquiv (σ.minMaxShift i) := ⟨{i}, minMaxShifts_singleton σ i⟩

namespace MinMaxEquiv

@[refl, simp]
protected theorem refl (σ : Perm (Fin n)) : σ.MinMaxEquiv σ := ⟨∅, minMaxShifts_empty σ⟩

@[symm]
protected theorem symm (h : σ.MinMaxEquiv τ) : τ.MinMaxEquiv σ := by
  obtain ⟨S, rfl⟩ := h
  exact ⟨S, by simp⟩

@[trans]
protected theorem trans (h : σ.MinMaxEquiv τ) (h' : τ.MinMaxEquiv υ) : σ.MinMaxEquiv υ := by
  obtain ⟨S, rfl⟩ := h
  obtain ⟨T, rfl⟩ := h'
  exact ⟨S ∆ T, (minMaxShifts_minMaxShifts σ S T).symm⟩

/-- M-equivalence is an equivalence relation. -/
protected theorem equivalence : Equivalence (MinMaxEquiv (n := n)) :=
  ⟨.refl, .symm, .trans⟩

/-- The min-max trees of M-equivalent permutations have the same shape. -/
theorem map_const_minMaxTree_ofFn_eq (h : σ.MinMaxEquiv τ) {β : Type*} (b : β) :
    (ofFn σ).minMaxTree.map (fun _ ↦ b) = (ofFn τ).minMaxTree.map fun _ ↦ b := by
  obtain ⟨S, rfl⟩ := h
  exact (map_const_minMaxTree_ofFn_minMaxShifts σ S b).symm

end MinMaxEquiv

variable (n) in
/-- M-equivalence as a setoid on the permutations of `Fin n`. -/
def minMaxSetoid : Setoid (Perm (Fin n)) := ⟨MinMaxEquiv, MinMaxEquiv.equivalence⟩

@[simp]
theorem minMaxSetoid_apply : minMaxSetoid n σ τ ↔ σ.MinMaxEquiv τ := Iff.rfl

/-- **M-equivalence through sequences of operators**: two permutations are M-equivalent exactly when
a finite sequence of operators `ψ_i` leads from one to the other. -/
theorem minMaxEquiv_iff_reflTransGen :
    σ.MinMaxEquiv τ ↔ Relation.ReflTransGen (fun σ τ ↦ ∃ i, σ.minMaxShift i = τ) σ τ := by
  constructor
  · rintro ⟨S, rfl⟩
    exact minMaxShifts_induction .refl fun i _ _ h ↦ h.tail ⟨i, rfl⟩
  · refine Relation.reflTransGen_le_of_equivalence_of_le MinMaxEquiv.equivalence ?_ σ τ
    rintro σ _ ⟨i, rfl⟩
    exact minMaxEquiv_minMaxShift σ i

/-- The permutations M-equivalent to `σ` are those obtained from `σ` by applying the operators `ψ_i`
for a set of positions `i` for which `ψ_i` does not fix `σ`. By `Equiv.Perm.injOn_minMaxShifts`,
each of them comes from exactly one such set. -/
theorem filter_minMaxEquiv_eq_image (σ : Perm (Fin n)) :
    ({τ | σ.MinMaxEquiv τ} : Finset (Perm (Fin n))) =
      (powerset {i | σ.minMaxShift i ≠ σ}).image σ.minMaxShifts := by
  ext τ
  simp only [mem_filter_univ, minMaxEquiv_def, mem_image, mem_powerset]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S.filter (σ.minMaxShift · ≠ σ), filter_subset_filter _ (subset_univ S),
    hS ▸ minMaxShifts_eq_minMaxShifts_iff.2 fun i hi ↦ by simp [hi]⟩, fun ⟨S, _, hS⟩ ↦ ⟨S, hS⟩⟩

/-- **The size of an M-equivalence class**: there are `2 ^ ι(σ)` permutations M-equivalent to `σ`,
where `ι(σ)` is the number of vertices of the min-max tree of `σ` with at least one child, that is,
of the vertices whose subtree has more than one vertex. -/
theorem card_filter_minMaxEquiv (σ : Perm (Fin n)) :
    #{τ | σ.MinMaxEquiv τ} =
      2 ^ (ofFn σ).minMaxTree.inorderSubtrees.countP fun s ↦ 1 < s.numNodes := by
  have hsubtrees : (ofFn σ).minMaxTree.inorderSubtrees =
      ofFn fun i : Fin n ↦ (ofFn σ).minMaxTree.inorderSubtrees[(i : ℕ)]'(by simp) :=
    List.ext_getElem (by simp) (by simp)
  rw [filter_minMaxEquiv_eq_image, card_image_of_injOn σ.injOn_minMaxShifts, card_powerset,
    hsubtrees, countP_ofFn]
  congr 2
  ext i
  simp [minMaxShift_eq_self_iff, one_lt_numNodes_iff_right_ne_nil
    (left_eq_nil_of_mem_inorderSubtrees_minMaxTree_of_right_eq_nil (getElem_mem _))]

end Equiv.Perm
