/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Tree.Plane.DepthFirstWalk
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Data.Int.Interval

/-!
# Labelled plane trees

A labelling of a plane tree `t` is an integer label function `ℓ : List ℕ → ℤ` on Ulam–Harris
addresses with root label `0`, whose labels at a vertex and at each of its children differ by at
most `1`, and which vanishes off the vertices of `t` (`TauCeti.PlaneTree.IsLabelling`). A
well-labelling has root label `1` and positive labels on the vertices instead
(`TauCeti.PlaneTree.IsWellLabelling`). These are the labelled trees of the
Cori–Vauquelin–Schaeffer bijection and the well-labelled trees of Chassaing–Schaeffer;
`TauCeti.LabelledTree n` and `TauCeti.WellLabelledTree n` collect them over the unlabelled plane
trees with `n` edges.

Since labels change by at most `1` along each edge, a labelling of a fixed tree is the same as an
assignment of an increment in `{-1, 0, 1}` to each nonroot vertex `u`, the increment of `ℓ` at `u`
being `ℓ u - ℓ (parent u)`: the inverse sums the increments along the path from the root
(`TauCeti.PlaneTree.sumIncrements`, `TauCeti.PlaneTree.labellingEquivIncrements`). Hence a tree
with `n + 1` vertices has `3 ^ n` labellings (`TauCeti.PlaneTree.natCard_labelling`), and there
are `3 ^ n * catalan n` labelled trees with `n` edges (`TauCeti.natCard_labelledTree`).

Lowering every label by `1` identifies the well-labellings with the labellings whose labels exceed
`-1` (`TauCeti.PlaneTree.wellLabellingEquivPosLabelling`), and the well-labelled trees with the
labelled trees satisfying this positivity condition (`TauCeti.wellLabelledTreeEquiv`).

## Main definitions

* `TauCeti.PlaneTree.IsLabelling`, `TauCeti.PlaneTree.IsWellLabelling`: labellings and
  well-labellings of a plane tree.
* `TauCeti.LabelledTree n`, `TauCeti.WellLabelledTree n`: labelled and well-labelled trees with
  `n` edges.
* `TauCeti.labelledTreeEquivSigma n`: a labelled tree as a tree together with a labelling.
* `TauCeti.PlaneTree.contourLabel t ℓ`: the labels read along the depth-first walk around `t`.
* `TauCeti.PlaneTree.sumIncrements t δ`: the label function whose increments are `δ`.
* `TauCeti.PlaneTree.childOffsetsEquiv t`: functions vanishing at the root and off the vertices,
  as families of offsets of the children of each vertex.
* `TauCeti.PlaneTree.labellingEquivIncrements t`: labellings of `t` as increments in `{-1, 0, 1}`
  on its nonroot vertices.
* `TauCeti.PlaneTree.wellLabellingEquivPosLabelling t`, `TauCeti.wellLabelledTreeEquiv n`:
  well-labellings as shifted labellings.

## Main results

* `TauCeti.PlaneTree.exists_labelling_equiv_increments`: labellings of a fixed tree correspond to
  increments in `{-1, 0, 1}` on its nonroot vertices.
* `TauCeti.PlaneTree.isLabelling_iff_contourLabel`: labellings in terms of the labels read along the
  depth-first walk, which change by at most `1` at each step.
* `TauCeti.PlaneTree.IsLabelling.forall_contourLabel_eq_iff`: a labelling is determined by these
  labels.
* `TauCeti.LabelledTree.ext_of_vertices`: a labelled tree is determined by its vertices and their
  labels.
* `TauCeti.PlaneTree.natCard_labelling`, `TauCeti.natCard_labelledTree`: the counts of labellings
  of a tree and of labelled trees with `n` edges.
* `TauCeti.PlaneTree.isWellLabelling_ite_mem_vertices`: the constant label `1` on the vertices is a
  well-labelling.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), §5.4.2, p. 31, for the labels read along the contour, and proof of
  Corollary 5.6, p. 34.
* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), §3.1, p. 7.
-/

public section

open Finset

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-- If the labels of every vertex and each of its children differ by at most `1`, then so do the
labels of a vertex `u` and of its parent `u.dropLast`; at the root, `[].dropLast = []`. -/
private theorem abs_sub_dropLast_le_one_of_edge {t : PlaneTree α} {ℓ : List ℕ → ℤ}
    (h : ∀ u ∈ t.vertices, ∀ j : ℕ, u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1)
    {u : List ℕ} (hu : u ∈ t.vertices) : |ℓ u - ℓ u.dropLast| ≤ 1 := by
  rcases eq_or_ne u [] with rfl | hne
  · simp
  have := h u.dropLast (dropLast_mem_vertices hu) (u.getLast hne)
  rw [List.dropLast_append_getLast hne] at this
  exact this hu

/-- A labelling of a plane tree: root label `0`, labels of a vertex and of its children differ
by at most `1`, and the label function vanishes off the vertices. -/
def IsLabelling (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ℓ [] = 0 ∧ (∀ u : List ℕ, u ∈ t.vertices →
    ∀ j : ℕ, u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
    ∀ u : List ℕ, u ∉ t.vertices → ℓ u = 0

theorem isLabelling_def (t : PlaneTree α) (ℓ : List ℕ → ℤ) :
    t.IsLabelling ℓ ↔ ℓ [] = 0 ∧ (∀ u : List ℕ, u ∈ t.vertices →
      ∀ j : ℕ, u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
      ∀ u : List ℕ, u ∉ t.vertices → ℓ u = 0 :=
  Iff.rfl

namespace IsLabelling

variable {t : PlaneTree α} {ℓ : List ℕ → ℤ}

/-- The root of a labelled tree has label `0`. -/
theorem apply_nil (h : t.IsLabelling ℓ) : ℓ [] = 0 :=
  h.1

/-- The labels of a vertex and of its child `u ++ [j]` differ by at most `1`. -/
theorem abs_sub_le_one (h : t.IsLabelling ℓ) {u : List ℕ} {j : ℕ}
    (hu : u ++ [j] ∈ t.vertices) : |ℓ (u ++ [j]) - ℓ u| ≤ 1 :=
  h.2.1 u (mem_vertices_of_append_mem hu) j hu

/-- A labelling vanishes off the vertices. -/
theorem apply_eq_zero_of_notMem (h : t.IsLabelling ℓ) {u : List ℕ} (hu : u ∉ t.vertices) :
    ℓ u = 0 :=
  h.2.2 u hu

/-- At every vertex `u` the label differs from that of the parent `u.dropLast` by at most `1`; at
the root, `[].dropLast = []`. -/
theorem abs_sub_dropLast_le_one (h : t.IsLabelling ℓ) {u : List ℕ} (hu : u ∈ t.vertices) :
    |ℓ u - ℓ u.dropLast| ≤ 1 :=
  abs_sub_dropLast_le_one_of_edge h.2.1 hu

end IsLabelling

/-! ### Labels along the depth-first walk -/

/-- The label read by the depth-first walk around a plane tree `t` at the step `i`: the label of the
address `t.contourAddr i`. After the end of the walk it is the label of the root. -/
def contourLabel (t : PlaneTree α) (ℓ : List ℕ → ℤ) (i : ℕ) : ℤ := ℓ (t.contourAddr i)

/-- The label read at the step `i` is the label of the address visited at the step `i`. -/
theorem contourLabel_def (t : PlaneTree α) (ℓ : List ℕ → ℤ) (i : ℕ) :
    t.contourLabel ℓ i = ℓ (t.contourAddr i) := (rfl)

/-- The first label read by the walk is that of the root. -/
@[simp]
theorem contourLabel_zero (t : PlaneTree α) (ℓ : List ℕ → ℤ) : t.contourLabel ℓ 0 = ℓ [] := by
  rw [contourLabel_def, contourAddr_zero]

/-- After the end of the walk, the label read is that of the root. -/
theorem contourLabel_eq_apply_nil_of_le (t : PlaneTree α) (ℓ : List ℕ → ℤ) {i : ℕ}
    (hi : 2 * (t.size - 1) ≤ i) : t.contourLabel ℓ i = ℓ [] := by
  rw [contourLabel_def, t.contourAddr_eq_nil_of_le hi]

/-- Consecutive labels read by the walk around a labelled tree differ by at most `1`. This also
holds after the end of the walk, where all labels are that of the root. -/
theorem IsLabelling.abs_contourLabel_add_one_sub_le_one {t : PlaneTree α} {ℓ : List ℕ → ℤ}
    (h : t.IsLabelling ℓ) (i : ℕ) : |t.contourLabel ℓ (i + 1) - t.contourLabel ℓ i| ≤ 1 := by
  by_cases hi : i < 2 * (t.size - 1)
  · rw [contourLabel_def, contourLabel_def]
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := t.contourAddr_add_one hi
    · rw [hj]
      exact h.abs_sub_le_one (hj ▸ contourAddr_mem_vertices t (i + 1))
    · rw [hj, abs_sub_comm]
      exact h.abs_sub_le_one (hj ▸ contourAddr_mem_vertices t i)
  · simp [t.contourLabel_eq_apply_nil_of_le ℓ (i := i) (by omega),
      t.contourLabel_eq_apply_nil_of_le ℓ (i := i + 1) (by omega)]

/-- **Labellings read along the depth-first walk.** A label function is a labelling iff the root has
label `0`, the label read by the walk changes by at most `1` at each step, and the function vanishes
off the vertices. -/
theorem isLabelling_iff_contourLabel {t : PlaneTree α} {ℓ : List ℕ → ℤ} :
    t.IsLabelling ℓ ↔ ℓ [] = 0 ∧
      (∀ i < 2 * (t.size - 1), |t.contourLabel ℓ (i + 1) - t.contourLabel ℓ i| ≤ 1) ∧
        ∀ u ∉ t.vertices, ℓ u = 0 := by
  refine ⟨fun h ↦ ⟨h.apply_nil, fun i _ ↦ h.abs_contourLabel_add_one_sub_le_one i,
    fun _ ↦ h.apply_eq_zero_of_notMem⟩, fun ⟨h₀, h, hoff⟩ ↦ ⟨h₀, fun u _ j hj ↦ ?_, hoff⟩⟩
  obtain ⟨i, hi, hi₁, hi₂⟩ :=
    exists_contourAddr_eq_dropLast_and_contourAddr_add_one_eq hj (by simp)
  simpa [contourLabel_def, hi₁, hi₂] using h i hi

/-- **A labelling is determined by the labels read along the depth-first walk**: two labellings of a
plane tree are equal iff the same labels are read at the `2 * (t.size - 1)` steps of the walk. -/
theorem IsLabelling.forall_contourLabel_eq_iff {t : PlaneTree α} {ℓ ℓ' : List ℕ → ℤ}
    (h : t.IsLabelling ℓ) (h' : t.IsLabelling ℓ') :
    (∀ i < 2 * (t.size - 1), t.contourLabel ℓ i = t.contourLabel ℓ' i) ↔ ℓ = ℓ' := by
  refine ⟨fun hw ↦ funext fun u ↦ ?_, fun hw _ _ ↦ hw ▸ rfl⟩
  by_cases hu : u ∈ t.vertices
  · by_cases hi : t.contourAddresses.idxOf u < 2 * (t.size - 1)
    · simpa only [contourLabel_def, contourAddr_idxOf hu] using hw _ hi
    · -- The walk is back at the root.
      rw [← contourAddr_idxOf hu, t.contourAddr_eq_nil_of_le (not_lt.1 hi), h.apply_nil,
        h'.apply_nil]
  · rw [h.apply_eq_zero_of_notMem hu, h'.apply_eq_zero_of_notMem hu]

variable (t : PlaneTree α)

/-- The label function with increments `δ`: at a vertex `u`, the sum of the increments `δ v` over
the nonroot vertices `v` on the path from the root to `u`, and `0` off the vertices. -/
noncomputable def sumIncrements (δ : List ℕ → ℤ) (u : List ℕ) : ℤ :=
  if u ∈ t.vertices then ∑ k ∈ range u.length, δ (u.take (k + 1)) else 0

theorem sumIncrements_def (δ : List ℕ → ℤ) (u : List ℕ) :
    t.sumIncrements δ u =
      if u ∈ t.vertices then ∑ k ∈ range u.length, δ (u.take (k + 1)) else 0 :=
  (rfl)

variable {t}

@[simp]
theorem sumIncrements_nil (δ : List ℕ → ℤ) : t.sumIncrements δ [] = 0 := by
  simp [sumIncrements]

theorem sumIncrements_of_notMem (δ : List ℕ → ℤ) {u : List ℕ} (hu : u ∉ t.vertices) :
    t.sumIncrements δ u = 0 := by
  simp [sumIncrements, hu]

/-- Along an edge, the label function with increments `δ` grows by the increment of the
child. -/
theorem sumIncrements_append_singleton (δ : List ℕ → ℤ) {u : List ℕ} {j : ℕ}
    (hu : u ++ [j] ∈ t.vertices) :
    t.sumIncrements δ (u ++ [j]) = t.sumIncrements δ u + δ (u ++ [j]) := by
  have hu' : u ∈ t.vertices := mem_vertices_of_append_mem hu
  simp only [sumIncrements, hu, hu', ↓reduceIte, List.length_append, List.length_singleton,
    sum_range_succ]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [List.take_append_of_le_length (by simp at hk; omega)]
  · rw [List.take_of_length_le (by simp)]

/-- The increment at a nonroot vertex `u` of the label function with increments `δ` is `δ u`. -/
theorem sumIncrements_sub_sumIncrements_dropLast (δ : List ℕ → ℤ) {u : List ℕ}
    (hu : u ∈ t.vertices) (hne : u ≠ []) :
    t.sumIncrements δ u - t.sumIncrements δ u.dropLast = δ u := by
  have h := sumIncrements_append_singleton (t := t) δ (u := u.dropLast) (j := u.getLast hne)
  rw [List.dropLast_append_getLast hne] at h
  exact sub_eq_of_eq_add' (h hu)

/-- The label function depends only on the increments at the nonroot vertices. -/
theorem sumIncrements_congr {δ δ' : List ℕ → ℤ}
    (h : ∀ v ∈ t.vertices, v ≠ [] → δ v = δ' v) : t.sumIncrements δ = t.sumIncrements δ' := by
  funext u
  simp only [sumIncrements]
  split_ifs with hu
  · refine sum_congr rfl fun k hk ↦ h _ (take_mem_vertices hu _) ?_
    simp only [mem_range] at hk
    rw [Ne, ← List.length_eq_zero_iff, List.length_take]
    omega
  · rfl

/-- A function with root label `0` that vanishes off the vertices, in particular a labelling, is
the label function of its own increments. -/
theorem sumIncrements_sub_dropLast {ℓ : List ℕ → ℤ} (h0 : ℓ [] = 0)
    (hoff : ∀ u ∉ t.vertices, ℓ u = 0) :
    t.sumIncrements (fun u ↦ ℓ u - ℓ u.dropLast) = ℓ := by
  funext u
  by_cases hu : u ∈ t.vertices
  · induction u using List.reverseRecOn with
    | nil => simp [h0]
    | append_singleton v j ih =>
      rw [sumIncrements_append_singleton _ hu, ih (mem_vertices_of_append_mem hu),
        List.dropLast_concat]
      ring
  · rw [sumIncrements_of_notMem _ hu, hoff u hu]

/-- The increment at the address `u` of a family `x` of tuples indexed by the vertices: at a child
`v ++ [j + 1]` of a vertex `v` it is the entry `x v j`. The values at the other addresses, in
particular at `[]`, are junk values. -/
private def childOffsetsIncrement (x : ∀ u : TreeVertex t, Fin (t.degreeAt u) → ℤ)
    (u : List ℕ) : ℤ :=
  if h : u.dropLast ∈ t.vertices ∧ u.getLastD 0 - 1 < t.degreeAt u.dropLast then
    x ⟨u.dropLast, h.1⟩ ⟨u.getLastD 0 - 1, h.2⟩ else 0

private theorem childOffsetsIncrement_append_singleton
    (x : ∀ u : TreeVertex t, Fin (t.degreeAt u) → ℤ) (u : TreeVertex t)
    (j : Fin (t.degreeAt u)) : childOffsetsIncrement x (u.val ++ [j.val + 1]) = x u j := by
  have key (v : List ℕ) (hv : v = u.val) (h : v ∈ t.vertices) (h' : j.val < t.degreeAt v) :
      x ⟨v, h⟩ ⟨j, h'⟩ = x u j := by
    subst hv
    rfl
  simpa [childOffsetsIncrement, u.property] using key _ List.dropLast_concat _ _

variable (t) in
/-- The functions on addresses with value `0` at the root and off the vertices correspond to the
families of integer tuples indexed by the vertices, the tuple at a vertex `u` having one entry for
each child of `u`: the difference of the values at the child and at `u`. -/
noncomputable def childOffsetsEquiv :
    {ℓ : List ℕ → ℤ // ℓ [] = 0 ∧ ∀ u ∉ t.vertices, ℓ u = 0} ≃
      (∀ u : TreeVertex t, Fin (t.degreeAt u) → ℤ) where
  toFun ℓ u j := ℓ.val (u.val ++ [j.val + 1]) - ℓ.val u.val
  invFun x := ⟨t.sumIncrements (childOffsetsIncrement x), sumIncrements_nil _,
    fun _ hu ↦ sumIncrements_of_notMem _ hu⟩
  left_inv ℓ := by
    refine Subtype.ext ((sumIncrements_congr fun v hv hne ↦ ?_).trans
      (sumIncrements_sub_dropLast ℓ.property.1 ℓ.property.2))
    obtain ⟨u, j, rfl⟩ : ∃ u j, v = u ++ [j] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨hj, hj'⟩ := append_singleton_mem_vertices_iff.1 hv
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [List.dropLast_concat]
    exact childOffsetsIncrement_append_singleton _ ⟨u, mem_vertices_of_append_mem hv⟩ ⟨j, hj'⟩
  right_inv x := by
    funext u j
    dsimp only
    rw [sumIncrements_append_singleton _ (append_singleton_mem_vertices_iff.2 ⟨by omega, j.isLt⟩),
      add_sub_cancel_left, childOffsetsIncrement_append_singleton]

/-- The entries of the tuple at `u` are the differences of the values at the children of `u` and
at `u`. -/
@[simp] theorem childOffsetsEquiv_apply
    (ℓ : {ℓ : List ℕ → ℤ // ℓ [] = 0 ∧ ∀ u ∉ t.vertices, ℓ u = 0}) (u : TreeVertex t)
    (j : Fin (t.degreeAt u)) :
    t.childOffsetsEquiv ℓ u j = ℓ.val (u.val ++ [j.val + 1]) - ℓ.val u.val :=
  (rfl)

/-- The value at the child `u ++ [j + 1]` of the function with offsets `x` is its value at `u`
plus the entry `x u j`. With the value `0` at the root, this computes the function at every
vertex. -/
theorem childOffsetsEquiv_symm_apply_append_singleton
    (x : ∀ u : TreeVertex t, Fin (t.degreeAt u) → ℤ) (u : TreeVertex t)
    (j : Fin (t.degreeAt u)) :
    (t.childOffsetsEquiv.symm x).val (u.val ++ [j.val + 1]) =
      (t.childOffsetsEquiv.symm x).val u.val + x u j := by
  rw [← sub_eq_iff_eq_add', ← childOffsetsEquiv_apply, Equiv.apply_symm_apply]

/-- Increments in `{-1, 0, 1}` at the nonroot vertices give a labelling. -/
theorem isLabelling_sumIncrements {δ : List ℕ → ℤ}
    (hδ : ∀ u ∈ t.vertices, u ≠ [] → |δ u| ≤ 1) :
    t.IsLabelling (t.sumIncrements δ) := by
  refine ⟨sumIncrements_nil δ, fun u _ j hj ↦ ?_, fun u hu ↦ sumIncrements_of_notMem δ hu⟩
  rw [sumIncrements_append_singleton δ hj, add_sub_cancel_left]
  exact hδ _ hj (by simp)

private theorem mem_erase_nil_iff {u : List ℕ} :
    u ∈ t.vertices.toFinset.erase [] ↔ u ∈ t.vertices ∧ u ≠ [] := by
  simp [Finset.mem_erase, and_comm]

/-- The nonempty prefixes `u.take (k + 1)`, `k < u.length`, of a vertex `u` are nonroot
vertices. -/
theorem take_add_one_mem_erase_nil {u : List ℕ} (hu : u ∈ t.vertices) {k : ℕ}
    (hk : k < u.length) : u.take (k + 1) ∈ t.vertices.toFinset.erase [] :=
  mem_erase_nil_iff.2 ⟨take_mem_vertices hu _,
    by simpa [List.take_eq_nil_iff] using List.ne_nil_of_length_pos (by omega : 0 < u.length)⟩

/-- An assignment of increments to the nonroot vertices of `t`, extended by `0` to all
addresses. -/
private def extendIncrements (x : ↥(t.vertices.toFinset.erase []) → ℤ)
    (u : List ℕ) : ℤ :=
  if h : u ∈ t.vertices.toFinset.erase [] then x ⟨u, h⟩ else 0

private theorem extendIncrements_of_mem {x : ↥(t.vertices.toFinset.erase []) → ℤ} {u : List ℕ}
    (h : u ∈ t.vertices.toFinset.erase []) : extendIncrements x u = x ⟨u, h⟩ := by
  simp [extendIncrements, h]

variable (t)

/-- The labellings of a fixed plane tree correspond to the assignments of an increment in
`{-1, 0, 1}` to each nonroot vertex `u`: the increment of a labelling `ℓ` at `u` is
`ℓ u - ℓ u.dropLast`, the label of `u` minus the label of its parent. The inverse sums the
increments along each path from the root. -/
noncomputable def labellingEquivIncrements :
    {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} ≃
      (↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) where
  toFun ℓ u := ⟨ℓ.val u.val - ℓ.val u.val.dropLast,
    ℓ.property.abs_sub_dropLast_le_one (mem_erase_nil_iff.1 u.property).1⟩
  invFun x := ⟨t.sumIncrements (extendIncrements fun u ↦ (x u).val),
    isLabelling_sumIncrements fun v hv hne ↦ by
      simpa [extendIncrements_of_mem (mem_erase_nil_iff.2 ⟨hv, hne⟩)] using (x _).property⟩
  left_inv ℓ := by
    refine Subtype.ext ?_
    refine (sumIncrements_congr fun v hv hne ↦ ?_).trans
      (sumIncrements_sub_dropLast ℓ.property.1 ℓ.property.2.2)
    rw [extendIncrements_of_mem (mem_erase_nil_iff.2 ⟨hv, hne⟩)]
  right_inv x := by
    funext u
    refine Subtype.ext ?_
    obtain ⟨hu, hne⟩ := mem_erase_nil_iff.1 u.property
    exact (sumIncrements_sub_sumIncrements_dropLast _ hu hne).trans
      (extendIncrements_of_mem u.property)

/-- The labelling with increments `x` is the label function of `x` extended by `0`. -/
private theorem labellingEquivIncrements_symm_apply_val
    (x : ↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) :
    (t.labellingEquivIncrements.symm x).val =
      t.sumIncrements (extendIncrements fun v ↦ (x v).val) :=
  rfl

/-- The increment of a labelling at a nonroot vertex `u` is the label of `u` minus the label of
its parent `u.dropLast`. -/
@[simp] theorem labellingEquivIncrements_apply_coe (ℓ : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ})
    (u : ↥(t.vertices.toFinset.erase [])) :
    (t.labellingEquivIncrements ℓ u : ℤ) = ℓ.val u.val - ℓ.val u.val.dropLast :=
  (rfl)

/-- At a vertex `u`, the labelling with increments `x` has label the sum of the increments at
the nonempty prefixes `u.take (k + 1)` of `u`. -/
theorem labellingEquivIncrements_symm_apply_coe_of_mem
    (x : ↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) {u : List ℕ}
    (hu : u ∈ t.vertices) :
    (t.labellingEquivIncrements.symm x).val u =
      ∑ k : Fin u.length, (x ⟨u.take (k + 1), take_add_one_mem_erase_nil hu k.isLt⟩ : ℤ) := by
  rw [labellingEquivIncrements_symm_apply_val]
  simp only [sumIncrements_def, hu, ↓reduceIte]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ extendIncrements _ (u.take (k + 1)))]
  exact sum_congr rfl fun k _ ↦ extendIncrements_of_mem _

/-- Off the vertices, the labelling with given increments vanishes. -/
@[simp] theorem labellingEquivIncrements_symm_apply_coe_of_notMem
    (x : ↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) {u : List ℕ}
    (hu : u ∉ t.vertices) : (t.labellingEquivIncrements.symm x).val u = 0 :=
  (t.labellingEquivIncrements.symm x).property.apply_eq_zero_of_notMem hu

/-- The labellings of a fixed plane tree are in bijection with the assignments of an increment in
`{-1, 0, 1}` to each nonroot vertex, the increment of `ℓ` at `u` being `ℓ u - ℓ (parent u)`. The
inverse sums the increments along each path from the root. -/
theorem exists_labelling_equiv_increments :
    ∃ g : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} ≃
        (↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}),
      ∀ (ℓ : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ}) (u : ↥(t.vertices.toFinset.erase [])),
        (g ℓ u).val = ℓ.val u.val - ℓ.val u.val.dropLast :=
  ⟨t.labellingEquivIncrements, fun _ _ ↦ rfl⟩

/-- There are three integers of absolute value at most `1`. -/
private theorem natCard_abs_le_one : Nat.card {a : ℤ // |a| ≤ 1} = 3 := by
  simpa using Int.natCard_abs_le 1

/-- A plane tree has `t.size - 1` nonroot vertices. -/
private theorem card_erase_nil :
    Fintype.card ↥(t.vertices.toFinset.erase []) = t.size - 1 := by
  simp [card_erase_of_mem, List.toFinset_card_of_nodup t.nodup_vertices, length_vertices]

/-- A plane tree has `3 ^ (t.size - 1)` labellings: one increment in `{-1, 0, 1}` for each of
its `t.size - 1` edges. -/
theorem natCard_labelling :
    Nat.card {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} = 3 ^ (t.size - 1) := by
  rw [Nat.card_congr t.labellingEquivIncrements, Nat.card_fun, natCard_abs_le_one,
    Nat.card_eq_fintype_card, card_erase_nil]

/-- A plane tree has finitely many labellings. -/
instance finite_labelling : Finite {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} :=
  Nat.finite_of_card_ne_zero (by simp [natCard_labelling])

/-- A plane tree has finitely many labellings with a given property. -/
instance finite_labelling_and (P : (List ℕ → ℤ) → Prop) :
    Finite {ℓ : List ℕ → ℤ // t.IsLabelling ℓ ∧ P ℓ} :=
  .of_equiv _ (Equiv.subtypeSubtypeEquivSubtypeInter _ P)

/-- The labellings of a plane tree with `n + 1` vertices correspond to the families of
increments in `{-1, 0, 1}` indexed by `Fin n`. -/
private noncomputable def labellingEquivFin {n : ℕ} (ht : t.size = n + 1) :
    {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} ≃ (Fin n → {a : ℤ // |a| ≤ 1}) :=
  t.labellingEquivIncrements.trans <|
    Equiv.arrowCongr (Fintype.equivFinOfCardEq (by rw [card_erase_nil, ht, Nat.add_sub_cancel]))
      (Equiv.refl _)

/-- A well-labelling of a plane tree (Chassaing–Schaeffer): root label `1`, labels of a vertex
and of its children differ by at most `1`, all labels on the vertices are positive, and the label
function vanishes off the vertices. -/
def IsWellLabelling (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ℓ [] = 1 ∧ (∀ u ∈ t.vertices, ∀ j : ℕ, u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
    (∀ u ∈ t.vertices, 1 ≤ ℓ u) ∧ ∀ u, u ∉ t.vertices → ℓ u = 0

theorem isWellLabelling_def (t : PlaneTree α) (ℓ : List ℕ → ℤ) :
    t.IsWellLabelling ℓ ↔
      ℓ [] = 1 ∧ (∀ u ∈ t.vertices, ∀ j : ℕ, u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
        (∀ u ∈ t.vertices, 1 ≤ ℓ u) ∧ ∀ u, u ∉ t.vertices → ℓ u = 0 :=
  Iff.rfl

/-- Every plane tree has a well-labelling: the constant label `1` on its vertices. -/
theorem isWellLabelling_ite_mem_vertices (t : PlaneTree α) :
    t.IsWellLabelling fun u ↦ if u ∈ t.vertices then 1 else 0 := by
  exact ⟨by simp, fun u hu j hj ↦ by simp [hu, hj], fun u hu ↦ by simp [hu],
    fun u hu ↦ by simp [hu]⟩

namespace IsWellLabelling

variable {t : PlaneTree α} {ℓ : List ℕ → ℤ}

/-- The root of a well-labelled tree has label `1`. -/
theorem apply_nil (h : t.IsWellLabelling ℓ) : ℓ [] = 1 :=
  h.1

/-- The labels of a vertex and of its child `u ++ [j]` differ by at most `1`. -/
theorem abs_sub_le_one (h : t.IsWellLabelling ℓ) {u : List ℕ} {j : ℕ}
    (hu : u ++ [j] ∈ t.vertices) : |ℓ (u ++ [j]) - ℓ u| ≤ 1 :=
  h.2.1 u (mem_vertices_of_append_mem hu) j hu

/-- Every vertex of a well-labelled tree has a positive label. -/
theorem one_le (h : t.IsWellLabelling ℓ) {u : List ℕ} (hu : u ∈ t.vertices) : 1 ≤ ℓ u :=
  h.2.2.1 u hu

/-- A well-labelling vanishes off the vertices. -/
theorem apply_eq_zero_of_notMem (h : t.IsWellLabelling ℓ) {u : List ℕ} (hu : u ∉ t.vertices) :
    ℓ u = 0 :=
  h.2.2.2 u hu

/-- At every vertex `u` the label differs from that of the parent `u.dropLast` by at most `1`. -/
theorem abs_sub_dropLast_le_one (h : t.IsWellLabelling ℓ) {u : List ℕ} (hu : u ∈ t.vertices) :
    |ℓ u - ℓ u.dropLast| ≤ 1 :=
  abs_sub_dropLast_le_one_of_edge h.2.1 hu

end IsWellLabelling

/-- The function equal to `ℓ u + c` at the vertices `u` of `t` and to `0` elsewhere. -/
private def shiftOnVertices (t : PlaneTree α) (c : ℤ) (ℓ : List ℕ → ℤ) (u : List ℕ) : ℤ :=
  if u ∈ t.vertices then ℓ u + c else 0

private theorem shiftOnVertices_of_mem {t : PlaneTree α} {c : ℤ} {ℓ : List ℕ → ℤ} {u : List ℕ}
    (hu : u ∈ t.vertices) : shiftOnVertices t c ℓ u = ℓ u + c := by
  simp [shiftOnVertices, hu]

private theorem shiftOnVertices_of_notMem {t : PlaneTree α} {c : ℤ} {ℓ : List ℕ → ℤ}
    {u : List ℕ} (hu : u ∉ t.vertices) : shiftOnVertices t c ℓ u = 0 := by
  simp [shiftOnVertices, hu]

/-- Shifting by `c` preserves the differences of labels along the edges. -/
private theorem shiftOnVertices_edge {t : PlaneTree α} {c : ℤ} {ℓ : List ℕ → ℤ} {u : List ℕ}
    {j : ℕ} (hu : u ++ [j] ∈ t.vertices) :
    shiftOnVertices t c ℓ (u ++ [j]) - shiftOnVertices t c ℓ u = ℓ (u ++ [j]) - ℓ u := by
  rw [shiftOnVertices_of_mem hu, shiftOnVertices_of_mem (mem_vertices_of_append_mem hu)]
  omega

/-- Shifting by `c` and then by `c'` with `c + c' = 0` gives back a function vanishing off the
vertices. -/
private theorem shiftOnVertices_shiftOnVertices_neg {t : PlaneTree α} {c : ℤ}
    {ℓ : List ℕ → ℤ} (hℓ : ∀ u ∉ t.vertices, ℓ u = 0) (c' : ℤ) (hc : c + c' = 0) :
    shiftOnVertices t c' (shiftOnVertices t c ℓ) = ℓ := by
  funext u
  by_cases hu : u ∈ t.vertices
  · rw [shiftOnVertices_of_mem hu, shiftOnVertices_of_mem hu]
    omega
  · rw [shiftOnVertices_of_notMem hu, hℓ u hu]

/-- Lowering every label by `1` turns the well-labellings of `t` into the labellings `ℓ` of `t`
whose labels become positive when the root label is raised to `1`, that is `0 < 1 + ℓ u` at
every vertex `u`. -/
def wellLabellingEquivPosLabelling (t : PlaneTree α) :
    {ℓ : List ℕ → ℤ // t.IsWellLabelling ℓ} ≃
      {ℓ : List ℕ → ℤ // t.IsLabelling ℓ ∧ ∀ u ∈ t.vertices, 0 < 1 + ℓ u} where
  toFun ℓ :=
    ⟨shiftOnVertices t (-1) ℓ.val,
      ⟨by rw [shiftOnVertices_of_mem (nil_mem_vertices t), ℓ.property.apply_nil]; omega,
        fun u _ j hu ↦ by rw [shiftOnVertices_edge hu]; exact ℓ.property.abs_sub_le_one hu,
        fun u hu ↦ shiftOnVertices_of_notMem hu⟩,
      fun u hu ↦ by have := ℓ.property.one_le hu; rw [shiftOnVertices_of_mem hu]; omega⟩
  invFun ℓ :=
    ⟨shiftOnVertices t 1 ℓ.val,
      by rw [shiftOnVertices_of_mem (nil_mem_vertices t), ℓ.property.1.apply_nil]; omega,
      fun u _ j hu ↦ by rw [shiftOnVertices_edge hu]; exact ℓ.property.1.abs_sub_le_one hu,
      fun u hu ↦ by have := ℓ.property.2 u hu; rw [shiftOnVertices_of_mem hu]; omega,
      fun u hu ↦ shiftOnVertices_of_notMem hu⟩
  left_inv ℓ := Subtype.ext <|
    shiftOnVertices_shiftOnVertices_neg (fun _ hu ↦ ℓ.property.apply_eq_zero_of_notMem hu) 1
      (by omega)
  right_inv ℓ := Subtype.ext <|
    shiftOnVertices_shiftOnVertices_neg (fun _ hu ↦ ℓ.property.1.apply_eq_zero_of_notMem hu) (-1)
      (by omega)

/-- At a vertex `u`, the labelling corresponding to a well-labelling `ℓ` has label `ℓ u - 1`. -/
@[simp] theorem wellLabellingEquivPosLabelling_apply_coe_of_mem (t : PlaneTree α)
    (ℓ : {ℓ : List ℕ → ℤ // t.IsWellLabelling ℓ}) {u : List ℕ} (hu : u ∈ t.vertices) :
    (t.wellLabellingEquivPosLabelling ℓ).val u = ℓ.val u - 1 :=
  (shiftOnVertices_of_mem hu).trans (sub_eq_add_neg _ _).symm

/-- Off the vertices, the labelling corresponding to a well-labelling vanishes. -/
@[simp] theorem wellLabellingEquivPosLabelling_apply_coe_of_notMem (t : PlaneTree α)
    (ℓ : {ℓ : List ℕ → ℤ // t.IsWellLabelling ℓ}) {u : List ℕ} (hu : u ∉ t.vertices) :
    (t.wellLabellingEquivPosLabelling ℓ).val u = 0 :=
  shiftOnVertices_of_notMem hu

/-- At a vertex `u`, the well-labelling corresponding to a labelling `ℓ` has label `ℓ u + 1`. -/
@[simp] theorem wellLabellingEquivPosLabelling_symm_apply_coe_of_mem (t : PlaneTree α)
    (ℓ : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ ∧ ∀ u ∈ t.vertices, 0 < 1 + ℓ u}) {u : List ℕ}
    (hu : u ∈ t.vertices) : (t.wellLabellingEquivPosLabelling.symm ℓ).val u = ℓ.val u + 1 :=
  shiftOnVertices_of_mem hu

/-- Off the vertices, the well-labelling corresponding to a labelling vanishes. -/
@[simp] theorem wellLabellingEquivPosLabelling_symm_apply_coe_of_notMem (t : PlaneTree α)
    (ℓ : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ ∧ ∀ u ∈ t.vertices, 0 < 1 + ℓ u}) {u : List ℕ}
    (hu : u ∉ t.vertices) : (t.wellLabellingEquivPosLabelling.symm ℓ).val u = 0 :=
  shiftOnVertices_of_notMem hu

end PlaneTree

/-- Labelled trees with `n` edges: unlabelled plane trees with `n + 1` vertices together with a
labelling. -/
@[expose] def LabelledTree (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsLabelling p.2}

theorem labelledTree_def (n : ℕ) : LabelledTree n =
    {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsLabelling p.2} :=
  (rfl)

/-- Two labelled trees with the same vertices and the same labels at the vertices are equal. -/
theorem LabelledTree.ext_of_vertices {n : ℕ} {x x' : LabelledTree n}
    (hv : ∀ v, v ∈ x.val.1.vertices ↔ v ∈ x'.val.1.vertices)
    (hl : ∀ v ∈ x.val.1.vertices, x.val.2 v = x'.val.2 v) : x = x' := by
  refine Subtype.ext (Prod.ext (PlaneTree.eq_of_forall_mem_vertices_iff hv) (funext fun v ↦ ?_))
  by_cases h : v ∈ x.val.1.vertices
  · exact hl v h
  · rw [x.property.2.apply_eq_zero_of_notMem h,
      x'.property.2.apply_eq_zero_of_notMem (mt (hv v).2 h)]

/-- A labelled tree with `n` edges is a plane tree with `n + 1` vertices together with a labelling
of this tree. -/
def labelledTreeEquivSigma (n : ℕ) : LabelledTree n ≃
    Σ t : {t : PlaneTree Unit // t.size = n + 1}, {ℓ : List ℕ → ℤ // t.val.IsLabelling ℓ} where
  -- The ascription and `rfl` below unfold the `@[expose]` definition `LabelledTree n` to its
  -- subtype, as recorded by `labelledTree_def`.
  toFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩⟩
  invFun y := (⟨(y.1.val, y.2.val), y.1.property, y.2.property⟩ :
    {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsLabelling p.2})
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first component is the underlying tree. -/
@[simp] theorem labelledTreeEquivSigma_apply_fst_coe {n : ℕ} (x : LabelledTree n) :
    ((labelledTreeEquivSigma n x).1 : PlaneTree Unit) = x.val.1 :=
  (rfl)

/-- The second component is the label function. -/
@[simp] theorem labelledTreeEquivSigma_apply_snd_coe {n : ℕ} (x : LabelledTree n) :
    ((labelledTreeEquivSigma n x).2 : List ℕ → ℤ) = x.val.2 :=
  (rfl)

/-- The labelled tree given by a tree and a labelling is the pair of the two. -/
@[simp] theorem labelledTreeEquivSigma_symm_apply_val {n : ℕ}
    (y : Σ t : {t : PlaneTree Unit // t.size = n + 1}, {ℓ : List ℕ → ℤ // t.val.IsLabelling ℓ}) :
    ((labelledTreeEquivSigma n).symm y).val = (y.1.val, y.2.val) :=
  (rfl)

/-- There are `3 ^ n * catalan n` labelled trees with `n` edges: `catalan n` plane trees with
`n + 1` vertices, each with `3 ^ n` labellings. -/
theorem natCard_labelledTree (n : ℕ) : Nat.card (LabelledTree n) = 3 ^ n * catalan n := by
  -- Split a labelled tree into its tree and its labelling, then trivialize the fibres.
  rw [Nat.card_congr ((labelledTreeEquivSigma n).trans (Equiv.sigmaEquivProdOfEquiv fun t ↦
      PlaneTree.labellingEquivFin t.val t.property))]
  simp [Nat.card_fun, PlaneTree.natCard_abs_le_one, PlaneTree.card_planeTree_size, mul_comm]

/-- There are finitely many labelled trees with `n` edges. -/
instance finite_labelledTree (n : ℕ) : Finite (LabelledTree n) :=
  .of_equiv _ (labelledTreeEquivSigma n).symm

/-- Well-labelled trees with `n` edges: unlabelled plane trees with `n + 1` vertices together with
a well-labelling. -/
@[expose] def WellLabelledTree (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsWellLabelling p.2}

theorem wellLabelledTree_def (n : ℕ) : WellLabelledTree n =
    {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsWellLabelling p.2} :=
  (rfl)

/-- Lowering every label by `1` identifies the well-labelled trees with `n` edges with the
labelled trees with `n` edges whose labels satisfy `0 < 1 + ℓ u` at every vertex `u`, by
`TauCeti.PlaneTree.wellLabellingEquivPosLabelling` on each tree. -/
def wellLabelledTreeEquiv (n : ℕ) :
    WellLabelledTree n ≃ {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, 0 < 1 + x.val.2 u} where
  -- The ascriptions below unfold the `@[expose]` definitions `LabelledTree n` and
  -- `WellLabelledTree n` to their subtypes, as recorded by `labelledTree_def` and
  -- `wellLabelledTree_def`; the tree component is unchanged, so `Prod.ext rfl` applies.
  toFun x :=
    let ℓ := x.val.1.wellLabellingEquivPosLabelling ⟨x.val.2, x.property.2⟩
    ⟨(⟨(x.val.1, ℓ.val), x.property.1, ℓ.property.1⟩ :
      {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsLabelling p.2}),
      ℓ.property.2⟩
  invFun x :=
    let ℓ := x.val.val.1.wellLabellingEquivPosLabelling.symm
      ⟨x.val.val.2, x.val.property.2, x.property⟩
    (⟨(x.val.val.1, ℓ.val), x.val.property.1, ℓ.property⟩ :
      {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsWellLabelling p.2})
  left_inv x := Subtype.ext <| Prod.ext rfl <| congrArg Subtype.val
    (x.val.1.wellLabellingEquivPosLabelling.symm_apply_apply ⟨x.val.2, x.property.2⟩)
  right_inv x := Subtype.ext <| Subtype.ext <| Prod.ext rfl <| congrArg Subtype.val
    (x.val.val.1.wellLabellingEquivPosLabelling.apply_symm_apply
      ⟨x.val.val.2, x.val.property.2, x.property⟩)

/-- There are finitely many well-labelled trees with `n` edges. -/
instance finite_wellLabelledTree (n : ℕ) : Finite (WellLabelledTree n) :=
  .of_equiv _ (wellLabelledTreeEquiv n).symm

/-- The labelled tree corresponding to a well-labelled tree has the same underlying tree. -/
@[simp] theorem wellLabelledTreeEquiv_apply_val_fst (n : ℕ) (x : WellLabelledTree n) :
    (wellLabelledTreeEquiv n x).val.val.1 = x.val.1 :=
  (rfl)

/-- The labels of the labelled tree corresponding to a well-labelled tree are given by
`TauCeti.PlaneTree.wellLabellingEquivPosLabelling`. -/
@[simp] theorem wellLabelledTreeEquiv_apply_val_snd (n : ℕ) (x : WellLabelledTree n) :
    (wellLabelledTreeEquiv n x).val.val.2 =
      (x.val.1.wellLabellingEquivPosLabelling ⟨x.val.2, x.property.2⟩).val :=
  (rfl)

/-- The well-labelled tree corresponding to a labelled tree has the same underlying tree. -/
@[simp] theorem wellLabelledTreeEquiv_symm_apply_val_fst (n : ℕ)
    (x : {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, 0 < 1 + x.val.2 u}) :
    ((wellLabelledTreeEquiv n).symm x).val.1 = x.val.val.1 :=
  (rfl)

/-- The labels of the well-labelled tree corresponding to a labelled tree are given by the
inverse of `TauCeti.PlaneTree.wellLabellingEquivPosLabelling`. -/
@[simp] theorem wellLabelledTreeEquiv_symm_apply_val_snd (n : ℕ)
    (x : {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, 0 < 1 + x.val.2 u}) :
    ((wellLabelledTreeEquiv n).symm x).val.2 =
      (x.val.val.1.wellLabellingEquivPosLabelling.symm
        ⟨x.val.val.2, x.val.property.2, x.property⟩).val :=
  (rfl)

section Checks

/-- The tree with one edge has three labellings: its child has label `-1`, `0` or `1`. -/
example :
    Nat.card {ℓ : List ℕ → ℤ // (PlaneTree.node () [PlaneTree.leaf ()]).IsLabelling ℓ} = 3 := by
  rw [PlaneTree.natCard_labelling]
  simp

/-- There are `3 * catalan 1 = 3` labelled trees with one edge. -/
example : Nat.card (LabelledTree 1) = 3 := by
  rw [natCard_labelledTree]
  simp

end Checks

end TauCeti
