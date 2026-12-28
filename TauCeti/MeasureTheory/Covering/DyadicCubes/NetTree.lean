/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Cover

/-!
# Nets with parents for the construction of a dyadic system

The construction of a dyadic system on a space of homogeneous type starts from maximal
`δ ^ k`-separated nets `centers k`, `k : ℤ`, together with a parent map from `centers (k + 1)` to
`centers k`. This file builds them for every scale `δ > 0` on every pseudometric space in which
separated subsets of balls are finite. The cubes of the dyadic system are later assembled from the
descendants of the net points.

## Main definitions

* `TauCeti.DyadicSystem.Construction.NetTree`: maximal separated nets at every level, with
  parents.
* `TauCeti.DyadicSystem.Construction.NetTree.parentPt`: the parent map as a map `X → X`.
* `TauCeti.DyadicSystem.Construction.netTree`: a `NetTree` on a space in which separated subsets of
  balls are finite.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open Metric Set

namespace TauCeti.DyadicSystem.Construction

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- A tree of maximal `δ ^ k`-separated nets with parent assignments and local finiteness.
Separation is `δ ^ k ≤ dist a b` and covering is `dist x z < δ ^ k`, the conventions of
Hytönen and Kairema; they are complementary, so a net is separated and covering with the same
radius. -/
structure NetTree (X : Type*) [PseudoMetricSpace X] (δ : ℝ) where
  /-- The maximal `δ ^ k`-separated net at level `k`. -/
  centers : ℤ → Set X
  /-- Distinct points of `centers k` are at distance at least `δ ^ k` from each other. -/
  pairwise_le_dist : ∀ k, (centers k).Pairwise fun a b ↦ δ ^ k ≤ dist a b
  /-- Every point of `X` lies within `δ ^ k` of some point of `centers k`. -/
  exists_mem_dist_lt : ∀ k x, ∃ z ∈ centers k, dist x z < δ ^ k
  /-- Parent map from the level-`(k + 1)` centres to the level-`k` centres. -/
  parent : ∀ k, centers (k + 1) → centers k
  /-- Every level-`(k + 1)` point lies within `δ ^ k` of its parent. -/
  dist_parent_lt : ∀ k (w : centers (k + 1)), dist w.val (parent k w).val < δ ^ k
  /-- A level-`k` point within `(1 / 2) * δ ^ k` is necessarily the parent. -/
  parent_eq_of_dist_lt : ∀ k (w : centers (k + 1)) {z}, z ∈ centers k →
    dist w.val z < (1 / 2) * δ ^ k → (parent k w).val = z
  /-- Every ball meets `centers k` in a finite set. -/
  finite_inter_ball : ∀ k x R, (centers k ∩ ball x R).Finite

namespace NetTree

/-- The parent of `w` at level `k`, as a point of `X`; it is `w` itself if
`w ∉ centers (k + 1)`. -/
noncomputable def parentPt (T : NetTree X δ) (k : ℤ) : X → X :=
  Function.extend Subtype.val (fun w ↦ (T.parent k w : X)) id

/-- On points of `centers (k + 1)`, `parentPt` is the parent map of the net tree. -/
@[simp]
theorem parentPt_coe (T : NetTree X δ) (k : ℤ) (w : T.centers (k + 1)) :
    T.parentPt k w = (T.parent k w : X) :=
  Subtype.val_injective.extend_apply _ _ w

/-- On `centers (k + 1)`, `parentPt` is the parent map of the net tree. -/
theorem parentPt_of_mem (T : NetTree X δ) (k : ℤ) {w : X} (hw : w ∈ T.centers (k + 1)) :
    T.parentPt k w = (T.parent k ⟨w, hw⟩).val :=
  T.parentPt_coe k ⟨w, hw⟩

/-- Off `centers (k + 1)`, `parentPt` is the identity. -/
@[simp]
theorem parentPt_of_notMem (T : NetTree X δ) (k : ℤ) {w : X} (hw : w ∉ T.centers (k + 1)) :
    T.parentPt k w = w :=
  Function.extend_val_apply' hw

/-- Level `k + (m + 1)` is the level `m` steps finer than `k + 1`. -/
theorem mem_centers_add_succ (T : NetTree X δ) {k : ℤ} {m : ℕ} {u : X} :
    u ∈ T.centers (k + (m + 1 : ℕ)) ↔ u ∈ T.centers (k + 1 + m) := by
  rw [show k + ((m + 1 : ℕ) : ℤ) = k + 1 + (m : ℤ) by omega]

/-- Parents of level-`(k + 1)` points lie in `centers k`. -/
theorem parentPt_mem (T : NetTree X δ) (k : ℤ) {w : X} (hw : w ∈ T.centers (k + 1)) :
    T.parentPt k w ∈ T.centers k := by
  rw [parentPt_of_mem T k hw]; exact (T.parent k ⟨w, hw⟩).property

/-- The map `parentPt` at level `k` moves every point by less than `δ ^ k`. -/
theorem dist_parentPt_lt (T : NetTree X δ) (k : ℤ) (w : X) :
    dist w (T.parentPt k w) < δ ^ k := by
  by_cases hw : w ∈ T.centers (k + 1)
  · rw [parentPt_of_mem T k hw]; exact T.dist_parent_lt k ⟨w, hw⟩
  · rw [parentPt_of_notMem T k hw, dist_self]
    exact dist_nonneg.trans_lt (T.exists_mem_dist_lt k w).choose_spec.2

/-- The scale `δ` of a net tree on a nonempty space is positive. -/
theorem delta_pos (T : NetTree X δ) (x : X) : 0 < δ := by
  obtain ⟨z, -, hz⟩ := T.exists_mem_dist_lt 1 x
  rw [zpow_one] at hz
  exact dist_nonneg.trans_lt hz

/-- A level-`k` point within `(1 / 2) * δ ^ k` of a level-`(k + 1)` point is necessarily its
parent. -/
theorem parentPt_eq_of_dist_lt (T : NetTree X δ) (k : ℤ) {w z : X}
    (hw : w ∈ T.centers (k + 1)) (hz : z ∈ T.centers k) (hlt : dist w z < (1 / 2) * δ ^ k) :
    T.parentPt k w = z := by
  rw [parentPt_of_mem T k hw]; exact T.parent_eq_of_dist_lt k ⟨w, hw⟩ hz hlt

/-- Each net `centers k` is countable. -/
theorem countable_centers (T : NetTree X δ) (k : ℤ) : (T.centers k).Countable := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact (Set.eq_empty_of_isEmpty (T.centers k)).symm ▸ countable_empty
  · rw [show T.centers k = ⋃ n : ℕ, (T.centers k ∩ ball x₀ n) by
      rw [← inter_iUnion, iUnion_ball_nat, inter_univ]]
    exact countable_iUnion fun n ↦ (T.finite_inter_ball k x₀ n).countable

end NetTree

/-- A `NetTree` of any scale `δ > 0` on a pseudometric space in which separated subsets of balls are
finite, for example on a space of homogeneous type. -/
noncomputable def netTree (hδ : 0 < δ)
    (hfin : ∀ (r : ℝ) (x : X) (R : ℝ) (S : Set X), 0 < r → (S.Pairwise fun a b ↦ r ≤ dist a b) →
      S ⊆ closedBall x R → S.Finite) : NetTree X δ := by
  classical
  let hnet := fun k : ℤ ↦
    TauCeti.Metric.exists_separated_forall_exists_dist_lt (X := X) (zpow_pos hδ k) univ
  let centers : ℤ → Set X := fun k ↦ (hnet k).choose
  have hsep : ∀ k, (centers k).Pairwise fun a b ↦ δ ^ k ≤ dist a b :=
    fun k ↦ (hnet k).choose_spec.2.1
  have hcov : ∀ k x, ∃ z ∈ centers k, dist x z < δ ^ k :=
    fun k x ↦ (hnet k).choose_spec.2.2 x (mem_univ x)
  let par : ∀ k, centers (k + 1) → centers k := fun k w ↦
    if h : ∃ z ∈ centers k, dist w.val z < (1 / 2) * δ ^ k then ⟨h.choose, h.choose_spec.1⟩
    else ⟨(hcov k w.val).choose, (hcov k w.val).choose_spec.1⟩
  refine
    { centers := centers
      pairwise_le_dist := hsep
      exists_mem_dist_lt := hcov
      parent := par
      dist_parent_lt := fun k w ↦ by
        dsimp only [par]; split_ifs with h
        · linarith [h.choose_spec.2, zpow_pos hδ k]
        · exact (hcov k w.val).choose_spec.2
      parent_eq_of_dist_lt := fun k w z hz hlt ↦ by
        have hex : ∃ z' ∈ centers k, dist w.val z' < (1 / 2) * δ ^ k := ⟨z, hz, hlt⟩
        dsimp only [par]; rw [dite_eq_left hex]; by_contra hne
        linarith [hsep k hex.choose_spec.1 hz hne, dist_triangle hex.choose w.val z,
          dist_comm hex.choose w.val, hex.choose_spec.2]
      finite_inter_ball := fun k x R ↦
        hfin _ x R _ (zpow_pos hδ k) ((hsep k).mono inter_subset_left)
          (inter_subset_right.trans ball_subset_closedBall) }

end TauCeti.DyadicSystem.Construction
