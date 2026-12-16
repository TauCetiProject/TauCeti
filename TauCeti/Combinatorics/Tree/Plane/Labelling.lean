/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Int.Order.Basic
public import TauCeti.Combinatorics.Tree.Plane.Address
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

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
(`TauCeti.PlaneTree.sumIncrements`, `TauCeti.PlaneTree.exists_labelling_equiv_increments`).

## Main definitions

* `TauCeti.PlaneTree.IsLabelling`, `TauCeti.PlaneTree.IsWellLabelling`: labellings and
  well-labellings of a plane tree.
* `TauCeti.LabelledTree n`, `TauCeti.WellLabelledTree n`: labelled and well-labelled trees with
  `n` edges.
* `TauCeti.PlaneTree.sumIncrements t δ`: the label function whose increments are `δ`.

## Main results

* `TauCeti.PlaneTree.exists_labelling_equiv_increments`: labellings of a fixed tree correspond to
  increments in `{-1, 0, 1}` on its nonroot vertices.
* `TauCeti.PlaneTree.isWellLabelling_ite_mem_vertices`: the constant label `1` on the vertices is a
  well-labelling.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), proof of Corollary 5.6, p. 34.
* P. Chassaing and G. Schaeffer, *Random planar lattices and integrated superBrownian excursion*,
  Probab. Theory Related Fields 128 (2004), §3.1, p. 7.
-/

public section

open Finset

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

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

/-- At every vertex `u` the label differs from that of the parent `u.dropLast` by at most `1`; at
the root, `[].dropLast = []`. -/
theorem abs_sub_dropLast_le_one {t : PlaneTree α} {ℓ : List ℕ → ℤ} (h : t.IsLabelling ℓ)
    {u : List ℕ} (hu : u ∈ t.vertices) : |ℓ u - ℓ u.dropLast| ≤ 1 := by
  rcases eq_or_ne u [] with rfl | hne
  · simp
  have := h.2.1 u.dropLast (dropLast_mem_vertices hu) (u.getLast hne)
  rw [List.dropLast_append_getLast hne] at this
  exact this hu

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

/-- Increments in `{-1, 0, 1}` at the nonroot vertices give a labelling. -/
theorem isLabelling_sumIncrements {δ : List ℕ → ℤ}
    (hδ : ∀ u ∈ t.vertices, u ≠ [] → |δ u| ≤ 1) :
    t.IsLabelling (t.sumIncrements δ) := by
  refine ⟨sumIncrements_nil δ, fun u _ j hj ↦ ?_, fun u hu ↦ sumIncrements_of_notMem δ hu⟩
  rw [sumIncrements_append_singleton δ hj, add_sub_cancel_left]
  exact hδ _ hj (by simp)

variable (t)

/-- The labellings of a fixed plane tree are in bijection with the assignments of an increment in
`{-1, 0, 1}` to each nonroot vertex, the increment of `ℓ` at `u` being `ℓ u - ℓ (parent u)`. The
inverse sums the increments along each path from the root. -/
theorem exists_labelling_equiv_increments :
    ∃ g : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ} ≃
        (↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}),
      ∀ (ℓ : {ℓ : List ℕ → ℤ // t.IsLabelling ℓ}) (u : ↥(t.vertices.toFinset.erase [])),
        (g ℓ u).val = ℓ.val u.val - ℓ.val u.val.dropLast := by
  classical
  -- extension by zero of an increment assignment to all addresses
  let ext (a : ↥(t.vertices.toFinset.erase []) → {a : ℤ // |a| ≤ 1}) (v : List ℕ) : ℤ :=
    if h : v ∈ t.vertices.toFinset.erase [] then (a ⟨v, h⟩).val else 0
  have hext (a) (v) (hv : v ∈ t.vertices) (hne : v ≠ []) : |ext a v| ≤ 1 := by
    simpa [ext, hv, hne] using (a ⟨v, by simp [hv, hne]⟩).property
  have hmem {u : List ℕ} (hu : u ∈ t.vertices.toFinset.erase []) :
      u ∈ t.vertices ∧ u ≠ [] := by
    simpa [and_comm] using hu
  refine ⟨{ toFun := fun ℓ u ↦ ⟨ℓ.val u.val - ℓ.val u.val.dropLast,
              abs_sub_dropLast_le_one ℓ.property (hmem u.property).1⟩
            invFun := fun a ↦ ⟨t.sumIncrements (ext a), isLabelling_sumIncrements (hext a)⟩
            left_inv := fun ℓ ↦ ?_
            right_inv := fun a ↦ ?_ }, fun _ _ ↦ rfl⟩
  · refine Subtype.ext ?_
    refine (sumIncrements_congr fun v hv hne ↦ ?_).trans
      (sumIncrements_sub_dropLast ℓ.property.1 ℓ.property.2.2)
    simp [ext, hv, hne]
  · funext u
    refine Subtype.ext ?_
    obtain ⟨hu, hne⟩ := hmem u.property
    exact (sumIncrements_sub_sumIncrements_dropLast _ hu hne).trans (by simp [ext, hu, hne])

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

end PlaneTree

/-- Labelled trees with `n` edges: unlabelled plane trees with `n + 1` vertices together with a
labelling. -/
def LabelledTree (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsLabelling p.2}

theorem labelledTree_def (n : ℕ) : LabelledTree n =
    {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsLabelling p.2} :=
  (rfl)

/-- Well-labelled trees with `n` edges: unlabelled plane trees with `n + 1` vertices together with
a well-labelling. -/
def WellLabelledTree (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsWellLabelling p.2}

theorem wellLabelledTree_def (n : ℕ) : WellLabelledTree n =
    {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsWellLabelling p.2} :=
  (rfl)

end TauCeti
