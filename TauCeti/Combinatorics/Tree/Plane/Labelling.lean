/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Address
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Group.Abs
import TauCeti.Data.Int.Interval

/-!
# Integer labellings of plane trees

A labelling of a plane tree `t` gives each vertex an integer label, the root having label `0`,
so that the labels of a vertex and of each of its children differ by at most `1`. These are the
labelled trees of the Cori–Vauquelin–Schaeffer bijection, which codes rooted pointed planar
quadrangulations with `n` faces by pairs of a labelled tree with `n` edges and a sign `±1`; up
to an additive constant, the labels are the distances to the marked vertex. Following the
Ulam–Harris addresses of `TauCeti.PlaneTree.vertices`, a labelling is a function `List ℕ → ℤ`
on addresses, normalized to vanish off the vertices so that each tree has finitely many
labellings.

This file defines

* `TauCeti.PlaneTree.IsLabelling t ℓ`, the property that `ℓ` labels the tree `t`;
* `TauCeti.LabelledTree n`, the plane trees with `n` edges together with a labelling;
* `TauCeti.PlaneTree.IsWellLabelling t ℓ` and `TauCeti.WellLabelledTree n`, the well-labellings
  of Chassaing and Schaeffer: root label `1`, positive labels and the same rule along edges.

The main result is `TauCeti.PlaneTree.labellingEquivIncrements`: a labelling of `t` is the same
as an assignment of an increment in `{-1, 0, 1}` to each non-root vertex `u`, namely the label
of `u` minus the label of its parent `u.dropLast`; conversely the label of a vertex is the sum
of the increments along its ancestral line
(`TauCeti.PlaneTree.labellingEquivIncrements_symm_apply_coe_of_mem`). Hence a tree with `n + 1`
vertices has `3 ^ n` labellings (`TauCeti.PlaneTree.natCard_labelling`), and the labelled trees
with `n` edges number `3 ^ n` times the plane trees with `n + 1` vertices
(`TauCeti.natCard_labelledTree_eq_three_pow_mul`). Lowering every label by `1` identifies the
well-labellings with the labellings whose labels exceed `-1`
(`TauCeti.PlaneTree.wellLabellingEquivPosLabelling`), and the well-labelled trees with the
labelled trees satisfying this positivity condition (`TauCeti.wellLabelledTreeEquiv`).

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, §5.3
  and the proof of Corollary 5.6.
* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian
  excursion*, §3.1.
-/

public section

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-- A labelling of the plane tree `t` by the function `ℓ` on addresses: the root has label `0`,
the labels of a vertex and of each of its children differ by at most `1`, and `ℓ` vanishes off
the vertices of `t`. -/
def IsLabelling (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ℓ [] = 0 ∧ (∀ (u : List ℕ) (j : ℕ), u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
    ∀ u ∉ t.vertices, ℓ u = 0

/-- Unfolds `TauCeti.PlaneTree.IsLabelling`. -/
theorem isLabelling_iff {t : PlaneTree α} {ℓ : List ℕ → ℤ} :
    t.IsLabelling ℓ ↔ ℓ [] = 0 ∧
      (∀ (u : List ℕ) (j : ℕ), u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
        ∀ u ∉ t.vertices, ℓ u = 0 :=
  Iff.rfl

/-- If the labels of every vertex and each of its children differ by at most `1`, then so do the
labels of a non-root vertex `u` and of its parent `u.dropLast`. -/
private theorem abs_sub_dropLast_le_one_of_edge {t : PlaneTree α} {ℓ : List ℕ → ℤ}
    (h : ∀ (u : List ℕ) (j : ℕ), u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1)
    {u : List ℕ} (hu : u ∈ t.vertices) (hne : u ≠ []) : |ℓ u - ℓ u.dropLast| ≤ 1 := by
  rw [← List.dropLast_append_getLast hne] at hu ⊢
  simpa using h _ _ hu

namespace IsLabelling

variable {t : PlaneTree α} {ℓ : List ℕ → ℤ}

/-- The root of a labelled tree has label `0`. -/
theorem apply_nil (h : t.IsLabelling ℓ) : ℓ [] = 0 :=
  h.1

/-- The labels of a vertex and of its child `u ++ [j]` differ by at most `1`. -/
theorem abs_sub_le_one (h : t.IsLabelling ℓ) {u : List ℕ} {j : ℕ}
    (hu : u ++ [j] ∈ t.vertices) : |ℓ (u ++ [j]) - ℓ u| ≤ 1 :=
  h.2.1 u j hu

/-- A labelling vanishes off the vertices. -/
theorem apply_eq_zero_of_notMem (h : t.IsLabelling ℓ) {u : List ℕ} (hu : u ∉ t.vertices) :
    ℓ u = 0 :=
  h.2.2 u hu

/-- The labels of a non-root vertex `u` and of its parent `u.dropLast` differ by at most `1`. -/
theorem abs_sub_dropLast_le_one (h : t.IsLabelling ℓ) {u : List ℕ} (hu : u ∈ t.vertices)
    (hne : u ≠ []) : |ℓ u - ℓ u.dropLast| ≤ 1 :=
  abs_sub_dropLast_le_one_of_edge h.2.1 hu hne

end IsLabelling

/-! ### Labels as sums of increments -/

/-- The sum of the values of `f` on the nonempty prefixes of `u`. -/
private def prefixSum (f : List ℕ → ℤ) (u : List ℕ) : ℤ :=
  ∑ k ∈ Finset.range u.length, f (u.take (k + 1))

private theorem prefixSum_nil (f : List ℕ → ℤ) : prefixSum f [] = 0 := by
  simp [prefixSum]

private theorem prefixSum_append_singleton (f : List ℕ → ℤ) (u : List ℕ) (j : ℕ) :
    prefixSum f (u ++ [j]) = prefixSum f u + f (u ++ [j]) := by
  rw [prefixSum, prefixSum, List.length_append, List.length_singleton, Finset.sum_range_succ,
    List.take_of_length_le (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [List.take_append_of_le_length (by omega)]

private theorem prefixSum_sub_dropLast (f : List ℕ → ℤ) {u : List ℕ} (hne : u ≠ []) :
    prefixSum f u - prefixSum f u.dropLast = f u := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [prefixSum_append_singleton, List.dropLast_append_getLast hne]
  omega

/-- A labelling is the sum of its increments along the ancestral line: the label of `u` is the
sum, over the nonempty prefixes `v` of `u`, of the increment `ℓ v - ℓ v.dropLast`. -/
theorem IsLabelling.eq_sum_take {t : PlaneTree α} {ℓ : List ℕ → ℤ} (h : t.IsLabelling ℓ)
    (u : List ℕ) :
    ℓ u = ∑ k ∈ Finset.range u.length, (ℓ (u.take (k + 1)) - ℓ (u.take (k + 1)).dropLast) := by
  change ℓ u = prefixSum (fun v ↦ ℓ v - ℓ v.dropLast) u
  induction u using List.reverseRecOn with
  | nil => rw [prefixSum_nil, h.apply_nil]
  | append_singleton v j ih =>
    rw [prefixSum_append_singleton, ← ih, List.dropLast_concat]
    omega

/-- The function on addresses whose value at a vertex `u` is the sum of `x` over the non-root
vertices on the path from the root to `u`, and which vanishes off the vertices. -/
private def ofIncrements (t : PlaneTree α) (x : List ℕ → ℤ) (u : List ℕ) : ℤ :=
  if u ∈ t.vertices then prefixSum x u else 0

private theorem ofIncrements_of_mem {t : PlaneTree α} {x : List ℕ → ℤ} {u : List ℕ}
    (hu : u ∈ t.vertices) : ofIncrements t x u = prefixSum x u := by
  simp [ofIncrements, hu]

private theorem ofIncrements_sub_dropLast {t : PlaneTree α} {x : List ℕ → ℤ} {u : List ℕ}
    (hu : u ∈ t.vertices) (hne : u ≠ []) :
    ofIncrements t x u - ofIncrements t x u.dropLast = x u := by
  rw [ofIncrements_of_mem hu, ofIncrements_of_mem (dropLast_mem_vertices hu),
    prefixSum_sub_dropLast x hne]

private theorem isLabelling_ofIncrements {t : PlaneTree α} {x : List ℕ → ℤ}
    (hx : ∀ u, |x u| ≤ 1) : t.IsLabelling (ofIncrements t x) := by
  refine ⟨by simp [ofIncrements_of_mem (nil_mem_vertices t), prefixSum_nil], fun u j hu ↦ ?_,
    fun u hu ↦ by simp [ofIncrements, hu]⟩
  have := ofIncrements_sub_dropLast (x := x) hu (by simp)
  rw [List.dropLast_concat] at this
  rw [this]
  exact hx _

/-- The increment function on addresses defined by an assignment `x` of increments to the
non-root vertices of `t`, extended by `0`. -/
private def incrementsExtend (t : PlaneTree α) (x : ↥(t.vertices.toFinset.erase []) → ℤ)
    (u : List ℕ) : ℤ :=
  if h : u ∈ t.vertices.toFinset.erase [] then x ⟨u, h⟩ else 0

private theorem incrementsExtend_of_mem {t : PlaneTree α}
    {x : ↥(t.vertices.toFinset.erase []) → ℤ} {u : List ℕ}
    (h : u ∈ t.vertices.toFinset.erase []) : incrementsExtend t x u = x ⟨u, h⟩ := by
  simp [incrementsExtend, h]

private theorem mem_erase_nil_iff {t : PlaneTree α} {u : List ℕ} :
    u ∈ t.vertices.toFinset.erase [] ↔ u ≠ [] ∧ u ∈ t.vertices := by
  rw [Finset.mem_erase, List.mem_toFinset]

/-- The nonempty prefixes `u.take (k + 1)`, `k < u.length`, of a vertex `u` are non-root
vertices. -/
theorem take_add_one_mem_erase_nil {t : PlaneTree α} {u : List ℕ} (hu : u ∈ t.vertices) {k : ℕ}
    (hk : k < u.length) : u.take (k + 1) ∈ t.vertices.toFinset.erase [] :=
  mem_erase_nil_iff.2
    ⟨by simpa [List.take_eq_nil_iff] using List.ne_nil_of_length_pos (by omega : 0 < u.length),
      take_mem_vertices hu _⟩

/-- The labellings of a plane tree `t` correspond to the assignments of an increment in
`{-1, 0, 1}` to each non-root vertex `u`: the increment of a labelling `ℓ` at `u` is
`ℓ u - ℓ u.dropLast`, the label of `u` minus the label of its parent. The inverse sums the
increments along the path from the root. -/
def labellingEquivIncrements (t : PlaneTree α) :
    {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} ≃
      (↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) where
  toFun ℓ u :=
    ⟨ℓ.val u.val - ℓ.val u.val.dropLast,
      ℓ.property.abs_sub_dropLast_le_one (mem_erase_nil_iff.1 u.property).2
        (mem_erase_nil_iff.1 u.property).1⟩
  invFun x :=
    ⟨ofIncrements t (incrementsExtend t fun u ↦ (x u).val),
      isLabelling_ofIncrements fun u ↦ by
        unfold incrementsExtend
        split_ifs
        exacts [(x _).property, by simp]⟩
  left_inv ℓ := by
    refine Subtype.ext (funext fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ t.vertices
    · rw [ofIncrements_of_mem hu]
      conv_rhs => rw [ℓ.property.eq_sum_take u]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [incrementsExtend_of_mem (take_add_one_mem_erase_nil hu (Finset.mem_range.1 hk))]
    · simp [ofIncrements, hu, ℓ.property.apply_eq_zero_of_notMem hu]
  right_inv x := by
    funext u
    obtain ⟨hne, hu⟩ := mem_erase_nil_iff.1 u.property
    refine Subtype.ext ?_
    dsimp only
    rw [ofIncrements_sub_dropLast hu hne, incrementsExtend_of_mem u.property]

/-- The increment of a labelling at a non-root vertex `u` is the label of `u` minus the label of
its parent `u.dropLast`. -/
@[simp] theorem labellingEquivIncrements_apply_coe (t : PlaneTree α)
    (ℓ : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ}) (u : ↥(t.vertices.toFinset.erase [])) :
    (t.labellingEquivIncrements ℓ u : ℤ) = ℓ.val u.val - ℓ.val u.val.dropLast :=
  (rfl)

/-- At a vertex `u`, the labelling with increments `x` has label the sum of the increments at
the nonempty prefixes `u.take (k + 1)` of `u`. -/
theorem labellingEquivIncrements_symm_apply_coe_of_mem (t : PlaneTree α)
    (x : ↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) {u : List ℕ}
    (hu : u ∈ t.vertices) :
    (t.labellingEquivIncrements.symm x).val u =
      ∑ k : Fin u.length, (x ⟨u.take (k + 1), take_add_one_mem_erase_nil hu k.isLt⟩ : ℤ) := by
  change ofIncrements t (incrementsExtend t fun v ↦ (x v).val) u = _
  rw [ofIncrements_of_mem hu, prefixSum,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ incrementsExtend t _ (u.take (k + 1)))]
  exact Finset.sum_congr rfl fun k _ ↦ incrementsExtend_of_mem _

/-- Off the vertices, the labelling with given increments vanishes. -/
@[simp] theorem labellingEquivIncrements_symm_apply_coe_of_notMem (t : PlaneTree α)
    (x : ↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) {u : List ℕ}
    (hu : u ∉ t.vertices) : (t.labellingEquivIncrements.symm x).val u = 0 :=
  (t.labellingEquivIncrements.symm x).property.apply_eq_zero_of_notMem hu

/-- There are three integers of absolute value at most `1`. -/
private theorem natCard_abs_le_one : Nat.card {a : ℤ // |a| ≤ 1} = 3 := by
  simpa using Int.natCard_abs_le 1

/-- A plane tree has `t.size - 1` non-root vertices. -/
private theorem card_erase_nil (t : PlaneTree α) :
    Fintype.card ↥(t.vertices.toFinset.erase []) = t.size - 1 := by
  rw [Fintype.card_coe, Finset.card_erase_of_mem (by simp),
    List.toFinset_card_of_nodup t.nodup_vertices, length_vertices]

/-- A plane tree has `3 ^ (t.size - 1)` labellings: one increment in `{-1, 0, 1}` for each of
its `t.size - 1` edges. -/
theorem natCard_labelling (t : PlaneTree α) :
    Nat.card {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} = 3 ^ (t.size - 1) := by
  rw [Nat.card_congr t.labellingEquivIncrements, Nat.card_fun, natCard_abs_le_one,
    Nat.card_eq_fintype_card, card_erase_nil]

/-- The labellings of a plane tree with `n + 1` vertices correspond to the families of
increments in `{-1, 0, 1}` indexed by `Fin n`. -/
private noncomputable def labellingEquivFin {n : ℕ} (t : PlaneTree α) (ht : t.size = n + 1) :
    {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} ≃ (Fin n → {a : ℤ // |a| ≤ 1}) :=
  t.labellingEquivIncrements.trans <|
    Equiv.arrowCongr (Fintype.equivFinOfCardEq (by rw [card_erase_nil, ht, Nat.add_sub_cancel]))
      (Equiv.refl _)

/-! ### Well-labellings -/

/-- A well-labelling of the plane tree `t` by the function `ℓ` on addresses: the root has label
`1`, every vertex has a positive label, the labels of a vertex and of each of its children differ
by at most `1`, and `ℓ` vanishes off the vertices of `t`. -/
def IsWellLabelling (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ℓ [] = 1 ∧ (∀ (u : List ℕ) (j : ℕ), u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
    (∀ u ∈ t.vertices, 1 ≤ ℓ u) ∧ ∀ u ∉ t.vertices, ℓ u = 0

/-- Unfolds `TauCeti.PlaneTree.IsWellLabelling`. -/
theorem isWellLabelling_iff {t : PlaneTree α} {ℓ : List ℕ → ℤ} :
    t.IsWellLabelling ℓ ↔ ℓ [] = 1 ∧
      (∀ (u : List ℕ) (j : ℕ), u ++ [j] ∈ t.vertices → |ℓ (u ++ [j]) - ℓ u| ≤ 1) ∧
        (∀ u ∈ t.vertices, 1 ≤ ℓ u) ∧ ∀ u ∉ t.vertices, ℓ u = 0 :=
  Iff.rfl

namespace IsWellLabelling

variable {t : PlaneTree α} {ℓ : List ℕ → ℤ}

/-- The root of a well-labelled tree has label `1`. -/
theorem apply_nil (h : t.IsWellLabelling ℓ) : ℓ [] = 1 :=
  h.1

/-- The labels of a vertex and of its child `u ++ [j]` differ by at most `1`. -/
theorem abs_sub_le_one (h : t.IsWellLabelling ℓ) {u : List ℕ} {j : ℕ}
    (hu : u ++ [j] ∈ t.vertices) : |ℓ (u ++ [j]) - ℓ u| ≤ 1 :=
  h.2.1 u j hu

/-- Every vertex of a well-labelled tree has a positive label. -/
theorem one_le (h : t.IsWellLabelling ℓ) {u : List ℕ} (hu : u ∈ t.vertices) : 1 ≤ ℓ u :=
  h.2.2.1 u hu

/-- A well-labelling vanishes off the vertices. -/
theorem apply_eq_zero_of_notMem (h : t.IsWellLabelling ℓ) {u : List ℕ} (hu : u ∉ t.vertices) :
    ℓ u = 0 :=
  h.2.2.2 u hu

/-- The labels of a non-root vertex `u` and of its parent `u.dropLast` differ by at most `1`. -/
theorem abs_sub_dropLast_le_one (h : t.IsWellLabelling ℓ) {u : List ℕ} (hu : u ∈ t.vertices)
    (hne : u ≠ []) : |ℓ u - ℓ u.dropLast| ≤ 1 :=
  abs_sub_dropLast_le_one_of_edge h.2.1 hu hne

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
        fun u j hu ↦ by rw [shiftOnVertices_edge hu]; exact ℓ.property.abs_sub_le_one hu,
        fun u hu ↦ shiftOnVertices_of_notMem hu⟩,
      fun u hu ↦ by have := ℓ.property.one_le hu; rw [shiftOnVertices_of_mem hu]; omega⟩
  invFun ℓ :=
    ⟨shiftOnVertices t 1 ℓ.val,
      by rw [shiftOnVertices_of_mem (nil_mem_vertices t), ℓ.property.1.apply_nil]; omega,
      fun u j hu ↦ by rw [shiftOnVertices_edge hu]; exact ℓ.property.1.abs_sub_le_one hu,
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

/-- The labelled trees with `n` edges: plane trees with `n + 1` vertices together with a
labelling. -/
abbrev LabelledTree (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsLabelling p.2}

/-- There are `3 ^ n` labelled trees with `n` edges for each plane tree with `n + 1` vertices. -/
theorem natCard_labelledTree_eq_three_pow_mul (n : ℕ) :
    Nat.card (LabelledTree n) = 3 ^ n * Nat.card {t : PlaneTree Unit // t.size = n + 1} := by
  -- Split a labelled tree into its tree and its labelling, then trivialize the fibres.
  let e : LabelledTree n ≃ Σ t : {t : PlaneTree Unit // t.size = n + 1},
      {ℓ : List ℕ → ℤ // t.val.IsLabelling ℓ} :=
    { toFun x := ⟨⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩⟩
      invFun y := ⟨(y.1.val, y.2.val), y.1.property, y.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr (e.trans (Equiv.sigmaEquivProdOfEquiv fun t ↦
      PlaneTree.labellingEquivFin t.val t.property)), Nat.card_prod, Nat.card_fun,
    PlaneTree.natCard_abs_le_one, Nat.card_fin, mul_comm]

/-- The well-labelled trees with `n` edges: plane trees with `n + 1` vertices together with a
well-labelling. -/
abbrev WellLabelledTree (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsWellLabelling p.2}

/-- Lowering every label by `1` identifies the well-labelled trees with `n` edges with the
labelled trees with `n` edges whose labels satisfy `0 < 1 + ℓ u` at every vertex `u`, by
`TauCeti.PlaneTree.wellLabellingEquivPosLabelling` on each tree. -/
def wellLabelledTreeEquiv (n : ℕ) :
    WellLabelledTree n ≃ {x : LabelledTree n // ∀ u ∈ x.val.1.vertices, 0 < 1 + x.val.2 u} where
  toFun x :=
    let ℓ := x.val.1.wellLabellingEquivPosLabelling ⟨x.val.2, x.property.2⟩
    ⟨⟨(x.val.1, ℓ.val), x.property.1, ℓ.property.1⟩, ℓ.property.2⟩
  invFun x :=
    let ℓ := x.val.val.1.wellLabellingEquivPosLabelling.symm
      ⟨x.val.val.2, x.val.property.2, x.property⟩
    ⟨(x.val.val.1, ℓ.val), x.val.property.1, ℓ.property⟩
  left_inv x := Subtype.ext <| Prod.ext rfl <| congrArg Subtype.val
    (x.val.1.wellLabellingEquivPosLabelling.symm_apply_apply ⟨x.val.2, x.property.2⟩)
  right_inv x := Subtype.ext <| Subtype.ext <| Prod.ext rfl <| congrArg Subtype.val
    (x.val.val.1.wellLabellingEquivPosLabelling.apply_symm_apply
      ⟨x.val.val.2, x.val.property.2, x.property⟩)

section Checks

/-- The tree with one edge has three labellings: its child has label `-1`, `0` or `1`. -/
example :
    Nat.card {ℓ : List ℕ → ℤ // (PlaneTree.node () [PlaneTree.leaf ()]).IsLabelling ℓ} = 3 := by
  rw [PlaneTree.natCard_labelling]
  simp

end Checks

end TauCeti
