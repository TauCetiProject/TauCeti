/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Set.Monotone
import TauCeti.Data.List.Rotate.Basic
import TauCeti.Data.Set.Function
import TauCeti.GroupTheory.Perm.Cycle.Sorted
import TauCeti.Order.Monotone.Union

/-!
# Shifting an extreme element of a finite set to the other end

Let `V = {v₁ < ⋯ < vₘ}` be a finite set in a linear order. The cycle `v₁ ↦ v₂ ↦ ⋯ ↦ vₘ ↦ v₁`,
which is `V.sort.formPerm`, moves the greatest element of `V` to the least one and is increasing on
the other elements. Its inverse moves the least element to the greatest one and is increasing on the
other elements. For a least or greatest element `a` of `V`, the permutation `V.extremeShift a` is
the one of these two that moves `a` to the other end of `V`. It keeps the relative order of the
elements of `V` other than `a`.

These permutations relabel the min-max trees of permutations, see
`TauCeti.Combinatorics.Enumerative.MinMaxTree.Shift`.

## Main definitions

* `Finset.extremeShift V a`: the inverse of the increasing cycle through `V` if `a` is at most every
  element of `V`, and the increasing cycle through `V` otherwise.

## Main results

* `Finset.isGreatest_extremeShift_apply_self`, `Finset.isLeast_extremeShift_apply_self`: the least
  element of `V` is moved to the greatest one, and the greatest one to the least one.
* `Finset.extremeShift_apply_eq_self_iff`: if `V` has at least two elements, the shift fixes none of
  them.
* `Finset.strictMonoOn_extremeShift`: the other elements of `V` keep their order.
* `Finset.extremeShift_extremeShift_apply_self`: shifting back is the inverse permutation.
* `Finset.extremeShift_map`: shifts are compatible with bijections that are increasing on `V`.
* `Finset.extremeShift_apply_lt_extremeShift_apply_self_iff`: the comparison of the extreme element
  with the elements of `V` is reversed.
* `StrictMonoOn.extremeShift_union`: a set on which the shift is strictly increasing can be enlarged
  by the lower and upper bounds of `V` outside `V`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, p. 58 (the
  definition of the operators `ψ_i`).
* The definition and the statements follow `blockShift`, `blockShift_apply_of_notMem`,
  `blockShift_eq_one_of_card_le_one`, `strictMonoOn_blockShift`, `blockShift_apply_self`,
  `blockShift_apply_self_ne`, `blockShift_blockShift_apply_self`, `blockShift_image` and
  `image_blockShift` in `EnumerativeCombinatorics/Permutation/CDIndex/MinMaxTree.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, where the elements are those of `Fin n`. The proof of
  `Finset.extremeShift_map` follows that of `blockShift_image`.
* `Finset.extremeShift_apply_lt_extremeShift_apply_self_iff` and `StrictMonoOn.extremeShift_union`
  correspond to `blockShift_lt_blockShift_apply_self_iff`, `blockShift_lt_iff_of_separated` and
  `lt_blockShift_iff_of_separated` in
  `EnumerativeCombinatorics/Permutation/CDIndex/PsiOperator.lean` there.
-/

public section

open Equiv

namespace Finset

variable {α : Type*} [LinearOrder α] {V : Finset α} {a v : α}

/-- The permutation moving a least or greatest element `a` of the finite set `V` to the other end of
`V`. If `V = {v₁ < ⋯ < vₘ}` and `a` is at most every element of `V`, it moves `v₁` to `vₘ` and `vₖ`
to `vₖ₋₁` for `k ≥ 2`. Otherwise it moves `vₘ` to `v₁` and `vₖ` to `vₖ₊₁` for `k < m`. Elements
outside `V` are fixed. -/
def extremeShift (V : Finset α) (a : α) : Perm α :=
  if ∀ v ∈ V, a ≤ v then V.sort.formPerm⁻¹ else V.sort.formPerm

/-- The shift is the inverse of the increasing cycle through `V` if `a` is at most every element of
`V`, and the increasing cycle through `V` otherwise. -/
theorem extremeShift_def (V : Finset α) (a : α) :
    V.extremeShift a = if ∀ v ∈ V, a ≤ v then V.sort.formPerm⁻¹ else V.sort.formPerm := (rfl)

/-- For the least element `a` of `V`, the shift is the inverse of the increasing cycle. -/
theorem extremeShift_of_isLeast (h : IsLeast (V : Set α) a) :
    V.extremeShift a = V.sort.formPerm⁻¹ :=
  ite_eq_left h.2

/-- If some element of `V` is smaller than `a`, the shift is the increasing cycle. -/
theorem extremeShift_of_lt (hv : v ∈ V) (h : v < a) : V.extremeShift a = V.sort.formPerm :=
  ite_eq_right fun h' ↦ (h' v hv).not_gt h

/-- For the greatest element `a` of `V`, the shift is the increasing cycle. -/
theorem extremeShift_of_isGreatest (h : IsGreatest (V : Set α) a) :
    V.extremeShift a = V.sort.formPerm := by
  by_cases h' : ∃ v ∈ V, v < a
  · obtain ⟨v, hv, hva⟩ := h'
    exact extremeShift_of_lt hv hva
  · -- Here `V = {a}` and both permutations are the identity.
    push Not at h'
    have hV : V = {a} := eq_singleton_iff_unique_mem.2
      ⟨h.1, fun w hw ↦ (h.2 hw).antisymm (h' w hw)⟩
    simp [extremeShift, hV]

/-- Elements outside `V` are fixed. -/
theorem extremeShift_apply_of_notMem (hv : v ∉ V) : V.extremeShift a v = v := by
  have h : V.sort.formPerm v = v := List.formPerm_apply_of_notMem (by simpa using hv)
  rw [extremeShift]
  split_ifs
  · rw [Perm.inv_eq_iff_eq, h]
  · exact h

/-- The shift maps `V` onto itself. -/
@[simp]
theorem map_extremeShift_self : V.map (V.extremeShift a).toEmbedding = V :=
  map_perm fun _ hv ↦ not_not.1 fun h ↦ hv (extremeShift_apply_of_notMem h)

/-- The shift preserves membership in `V`. -/
@[simp]
theorem extremeShift_apply_mem_iff : V.extremeShift a v ∈ V ↔ v ∈ V :=
  (V.extremeShift a).injective.apply_mem_iff_of_eq_self (K := V) (s := V)
    (fun _ ↦ extremeShift_apply_of_notMem) subset_rfl v

/-- The shift is the identity exactly when `V` has at most one element. -/
theorem extremeShift_eq_one_iff : V.extremeShift a = 1 ↔ #V ≤ 1 := by
  have h : V.sort.formPerm = 1 ↔ #V ≤ 1 := by
    rw [List.formPerm_eq_one_iff _ (sort_nodup _ _), length_sort]
  rw [extremeShift]
  split_ifs
  · rw [inv_eq_one, h]
  · exact h

/-- The shift fixes an element of `V` exactly when `V` has no other element. By
`Finset.extremeShift_eq_one_iff`, the shift is then the identity. -/
theorem extremeShift_apply_eq_self_iff (hv : v ∈ V) : V.extremeShift a v = v ↔ #V ≤ 1 := by
  have h : V.sort.formPerm v = v ↔ #V ≤ 1 := by
    rw [List.formPerm_apply_mem_eq_self_iff _ (sort_nodup _ _) _ ((mem_sort _).2 hv), length_sort]
  rw [extremeShift]
  split_ifs
  · rw [Perm.inv_eq_iff_eq, eq_comm, h]
  · exact h

/-- The shift moves the least element of `V` to the greatest one. -/
theorem isGreatest_extremeShift_apply_self (h : IsLeast (V : Set α) a) :
    IsGreatest (V : Set α) (V.extremeShift a a) := by
  have hg := V.isGreatest_max' ⟨a, h.1⟩
  rwa [extremeShift_of_isLeast h, h.unique (isLeast_formPerm_sort_apply hg), Perm.coe_inv,
    symm_apply_apply]

/-- The shift moves the greatest element of `V` to the least one. -/
theorem isLeast_extremeShift_apply_self (h : IsGreatest (V : Set α) a) :
    IsLeast (V : Set α) (V.extremeShift a a) := by
  rw [extremeShift_of_isGreatest h]
  exact isLeast_formPerm_sort_apply h

/-- The shift of an extreme element `a` keeps the order of the other elements of `V`. -/
theorem strictMonoOn_extremeShift (h : IsLeast (V : Set α) a ∨ IsGreatest (V : Set α) a) :
    StrictMonoOn (V.extremeShift a) (V \ {a}) := by
  obtain h | h := h
  · have hg := V.isGreatest_max' ⟨a, h.1⟩
    have key : ∀ x ∈ (V \ {a} : Set α),
        V.extremeShift a x ∈ (V \ {V.max' ⟨a, h.1⟩} : Set α) := fun x hx ↦ by
      refine ⟨extremeShift_apply_mem_iff.2 hx.1, fun h' ↦ hx.2 ?_⟩
      rw [Set.mem_singleton_iff, ← (isGreatest_extremeShift_apply_self h).unique hg] at h'
      exact (V.extremeShift a).injective h'
    exact Function.strictMonoOn_of_rightInvOn_of_mapsTo (strictMonoOn_formPerm_sort hg)
      (fun x _ ↦ by simp [extremeShift_of_isLeast h]) key
  · rw [extremeShift_of_isGreatest h]
    exact strictMonoOn_formPerm_sort h

/-- Shifting an extreme element of `V` back is the inverse permutation. -/
theorem extremeShift_extremeShift_apply_self
    (h : IsLeast (V : Set α) a ∨ IsGreatest (V : Set α) a) :
    V.extremeShift (V.extremeShift a a) = (V.extremeShift a)⁻¹ := by
  obtain h | h := h
  · rw [extremeShift_of_isGreatest (isGreatest_extremeShift_apply_self h),
      extremeShift_of_isLeast h, inv_inv]
  · rw [extremeShift_of_isLeast (isLeast_extremeShift_apply_self h), extremeShift_of_isGreatest h]

/-- Relabeling along a bijection that is increasing on `V` transports the shift. For a permutation
`e`, the right-hand side is `e * V.extremeShift a * e⁻¹` by `Equiv.permCongr_eq_mul`. -/
theorem extremeShift_map {β : Type*} [LinearOrder β] {e : α ≃ β} (he : StrictMonoOn e V)
    (ha : a ∈ V) : (V.map e.toEmbedding).extremeShift (e a) = e.permCongr (V.extremeShift a) := by
  have hsort : (V.map e.toEmbedding).sort.formPerm = e.permCongr V.sort.formPerm := by
    rw [← StrictMonoOn.map_finsetSort e.toEmbedding V he, coe_toEmbedding, List.formPerm_map_equiv]
  have hle : (∀ v ∈ V.map e.toEmbedding, e a ≤ v) ↔ ∀ v ∈ V, a ≤ v := by
    simp only [forall_mem_map, coe_toEmbedding]
    exact forall₂_congr fun v hv ↦ he.le_iff_le ha hv
  simp only [extremeShift, hle, hsort]
  split_ifs
  · rw [← permCongrHom_coe, map_inv]
  · rfl

/-- The shift of an extreme element `a` of `V` reverses the comparison of `a` with the elements of
`V`. For `v = a` both sides are false. -/
theorem extremeShift_apply_lt_extremeShift_apply_self_iff
    (h : IsLeast (V : Set α) a ∨ IsGreatest (V : Set α) a) (hv : v ∈ V) :
    V.extremeShift a v < V.extremeShift a a ↔ a < v := by
  obtain rfl | hva := eq_or_ne v a
  · simp
  have hv' := extremeShift_apply_mem_iff (a := a).2 hv
  obtain h | h := h
  · exact iff_of_true (((isGreatest_extremeShift_apply_self h).2 hv').lt_of_ne <|
      (V.extremeShift a).injective.ne hva) ((h.2 hv).lt_of_ne' hva)
  · exact iff_of_false ((isLeast_extremeShift_apply_self h).2 hv').not_gt (h.2 hv).not_gt

/-- If the shift is strictly increasing on a set `W`, then it is strictly increasing on the union of
`W` and the set of the lower and upper bounds of `V` that do not belong to `V`. -/
theorem _root_.StrictMonoOn.extremeShift_union {W : Set α}
    (hW : StrictMonoOn (V.extremeShift a) W) :
    StrictMonoOn (V.extremeShift a) (W ∪ ((lowerBounds V ∪ upperBounds V) \ V)) :=
  hW.union_lowerBounds_union_upperBounds_sdiff (fun _ ↦ extremeShift_apply_mem_iff.2)
    fun _ ↦ extremeShift_apply_of_notMem

end Finset
