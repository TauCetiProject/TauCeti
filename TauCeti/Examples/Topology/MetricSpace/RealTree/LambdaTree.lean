/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.GroupTheory.LambdaTree.MetricSpace
import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.Normed.Group.AddCircle.Geodesic
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.Arc
import TauCeti.Topology.MetricSpace.RealTree.FourPoint
import TauCeti.Topology.MetricSpace.RealTree.LambdaTree

/-!
# Checks for the axioms of a `Λ`-tree on metric spaces

By `TauCeti.isRealTree_iff_lambdaTree_axioms`, a nonempty metric space is a real tree if and only
if it is geodesic and satisfies the axioms (T2) and (T3) of a `Λ`-tree for `Λ = ℝ`. The examples
here test the three conditions.

* The real line satisfies all of them, and its segments are the intervals.
* The circle `AddCircle p`, `p > 0`, is geodesic but (T3) fails: the two half-circles from `0` to
  its antipode are segments with a common endpoint, and they meet only in `0` and its antipode.
* The vertices of a cycle of length four, realized as the classes of `0, 1, 2, 3` in `AddCircle 4`,
  satisfy (T2) and (T3), because every segment is a singleton, but the space is not geodesic. With
  integer segments instead of real ones it is geodesic, and it is (T3) that fails:
  this is `TauCeti.LambdaMetric.exists_isGeodesic_not_isTree`.
-/

public section

open Set TauCeti.LambdaMetric

namespace TauCeti.Examples.RealTree

/-! ### The real line -/

/-- The real line is a `Λ`-tree for `Λ = ℝ`, as an ordered group. -/
example : (ofDist ℝ).IsTree := by
  rw [ofDist_real]
  exact isTree_self

/-- The real line is a `Λ`-tree for `Λ = ℝ`, as a real tree. -/
example : (ofDist ℝ).IsTree :=
  isRealTree_iff_isTree_ofDist.1 isRealTree_real

/-- The segments of the real line, as a `Λ`-tree, are the intervals. -/
example (S : Set ℝ) (a b : ℝ) : (ofDist ℝ).IsSegment S a b ↔ S = uIcc a b := by
  rw [isRealTree_real.isSegment_ofDist_iff, Real.treeSegment_eq_uIcc]

/-! ### The circle -/

section Circle

variable {p : ℝ}

/-- The half-circle `s ↦ s`, `0 ≤ s ≤ p / 2`, is a segment from `0` to its antipode. -/
theorem isSegment_halfCircle (hp : 0 < p) :
    (ofDist (AddCircle p)).IsSegment ((fun s : ℝ => (s : AddCircle p)) '' Icc 0 (p / 2)) 0
      (p / 2 : ℝ) := by
  refine isSegment_iff_exists_Icc.2 ⟨0, p / 2, _, by positivity, AddCircle.coe_zero p, rfl,
    (isometricOn_iff _).2 fun s hs t ht => ?_, rfl⟩
  rw [ofDist_apply, dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 (by grind)

/-- The half-circle `s ↦ -s`, `0 ≤ s ≤ p / 2`, is a segment from `0` to its antipode. -/
theorem isSegment_halfCircle_neg (hp : 0 < p) :
    (ofDist (AddCircle p)).IsSegment ((fun s : ℝ => -(s : AddCircle p)) '' Icc 0 (p / 2)) 0
      (p / 2 : ℝ) := by
  have h := isometry_neg.isSegment_ofDist_image_iff.2 (isSegment_halfCircle hp)
  rwa [image_image, neg_zero, ← AddCircle.coe_neg, AddCircle.coe_neg_period_div_two] at h

/-- **(T3) fails on the circle.** The intersection of the two half-circles from `0` to its antipode
is not a segment. -/
theorem not_isSegment_halfCircle_inter (hp : 0 < p) (x y : AddCircle p) :
    ¬ (ofDist (AddCircle p)).IsSegment
      ((fun s : ℝ => (s : AddCircle p)) '' Icc 0 (p / 2) ∩
        (fun s : ℝ => -(s : AddCircle p)) '' Icc 0 (p / 2)) x y := by
  rw [AddCircle.image_Icc_inter_image_neg_Icc hp.le]
  intro h
  have hne := (AddCircle.coe_half_period_ne_zero hp.ne').symm
  exact (h.isConnected.isPreconnected.infinite_of_nontrivial (nontrivial_pair hne)) (toFinite _)

/-- The circle is geodesic. -/
example : (ofDist (AddCircle p)).IsGeodesic :=
  isGeodesic_ofDist_iff.2 inferInstance

/-- The circle is not a real tree, by the failure of (T3). -/
example (hp : 0 < p) : ¬ IsRealTree (AddCircle p) := fun h =>
  have ⟨w, hw⟩ := (isRealTree_iff_lambdaTree_axioms.1 h).2.2 _ _ _ _ _
    (isSegment_halfCircle hp) (isSegment_halfCircle_neg hp)
  not_isSegment_halfCircle_inter hp _ w hw

end Circle

/-! ### The vertices of a cycle of length four -/

/-- The vertex `i` of a cycle of length four, as the class of `i` in the circle of length four. -/
noncomputable def fourCycleVertex (i : Fin 4) : AddCircle (4 : ℝ) :=
  ((i : ℕ) : ℝ)

/-- The vertex `i` is the class of `i`. -/
theorem fourCycleVertex_def (i : Fin 4) :
    fourCycleVertex i = (((i : ℕ) : ℝ) : AddCircle (4 : ℝ)) :=
  (rfl)

/-- The vertices of `fourCycleVertex` are at the distances of the path metric of the cycle: `1` for
neighbours and `2` for opposite vertices. -/
theorem dist_fourCycleVertex (i j : Fin 4) :
    dist (fourCycleVertex i) (fourCycleVertex j) =
      if i = j then 0 else if i - j = 2 then 2 else 1 := by
  rw [fourCycleVertex_def, fourCycleVertex_def, dist_eq_norm, ← AddCircle.coe_sub,
    AddCircle.norm_eq]
  fin_cases i <;> fin_cases j <;> norm_num <;> decide

/-- The circle fails the four-point condition at these vertices, which are at quarter turns. -/
example : ¬ FourPointCondition (AddCircle (4 : ℝ)) := fun h => by
  have h4 := h.dist_add_dist_le_max (fourCycleVertex 0) (fourCycleVertex 2)
    (fourCycleVertex 1) (fourCycleVertex 3)
  simp only [dist_fourCycleVertex] at h4
  norm_num +decide at h4

/-- (T2) and (T3) hold for the vertices of the cycle, whose segments are singletons. -/
example :
    (∀ (x y z : range fourCycleVertex) (S S' : Set (range fourCycleVertex)),
      (ofDist _).IsSegment S x y → (ofDist _).IsSegment S' y z → S ∩ S' = {y} →
        (ofDist _).IsSegment (S ∪ S') x z) ∧
    ∀ (x y z : range fourCycleVertex) (S S' : Set (range fourCycleVertex)),
      (ofDist _).IsSegment S x y → (ofDist _).IsSegment S' x z →
        ∃ w, (ofDist _).IsSegment (S ∩ S') x w := by
  simp only [isSegment_ofDist_iff_of_totallyDisconnectedSpace]
  grind

/-- The vertices of the cycle are not a real tree: they are not geodesic, since no segment joins
two distinct vertices. -/
example : ¬ (ofDist (range fourCycleVertex)).IsGeodesic ∧ ¬ IsRealTree (range fourCycleVertex) := by
  have h : ¬ (ofDist (range fourCycleVertex)).IsGeodesic := fun h => by
    obtain ⟨S, hS⟩ := isGeodesic_iff.1 h ⟨_, 0, rfl⟩ ⟨_, 1, rfl⟩
    have h01 : fourCycleVertex 0 = fourCycleVertex 1 :=
      Subtype.mk.inj (isSegment_ofDist_iff_of_totallyDisconnectedSpace.1 hS).1
    have hd := dist_fourCycleVertex 0 1
    rw [h01, dist_self, ite_eq_right (by decide), ite_eq_right (by decide)] at hd
    exact zero_ne_one hd
  exact ⟨h, fun hT => h (isRealTree_iff_isTree_ofDist.1 hT).isGeodesic⟩

end TauCeti.Examples.RealTree
