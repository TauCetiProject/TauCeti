/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.LocalTopology
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# The local ultrametric on plane trees

The local topology on locally finite plane trees is given by the distance
`dist T S = (1 / 2) ^ h`, for `T ≠ S`, where `h` is the largest height at which `T` and `S` have the
same truncation. With this distance the space of locally finite plane trees is a complete
ultrametric space: two trees are close when they agree up to a large height. The closed ball of
radius `(1 / 2) ^ h` around `T` is the truncation cylinder of `T` at height `h`.

The metric is `TauCeti.LocallyFiniteTree.metricSpace`. As with Mathlib's `PiNat.metricSpace`, it is
not a global instance, and it is used through
`attribute [local instance] TauCeti.LocallyFiniteTree.metricSpace`. The topology of this metric is
by definition the local topology. Its uniformity is not the one that `LocallyFiniteTree` inherits
from the product `List ℕ → ℕ`: for the latter, two trees that differ only in the number of
children of the `n`-th child of the root are close when `n` is large, while their distance is
always `1 / 2`.

## Main definitions

* `TauCeti.LocallyFiniteTree.metricSpace`: the local ultrametric.

## Main statements

* `TauCeti.LocallyFiniteTree.dist_le_pow_iff`, `TauCeti.LocallyFiniteTree.dist_lt_pow_iff` and
  `TauCeti.LocallyFiniteTree.dist_eq_pow_iff`: the distance in terms of the truncations at one
  height or at two successive heights. `TauCeti.LocallyFiniteTree.dist_eq_pow_sSup` is the formula
  of Abraham–Delmas.
* `TauCeti.LocallyFiniteTree.isUltrametricDist`: the strong triangle inequality.
* `TauCeti.LocallyFiniteTree.closedBall_pow_eq` and `TauCeti.LocallyFiniteTree.ball_pow_eq`: the
  closed and open balls of radius `(1 / 2) ^ h` around `T` are the truncation cylinders of `T` at
  the heights `h` and `h + 1`.
* `TauCeti.LocallyFiniteTree.completeSpace`: the metric is complete.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.1, p. 5: the distance `δ`, and Lemma 2.1.
-/

public section

namespace TauCeti.LocallyFiniteTree

open Filter Topology Metric

/-- Two trees have the same truncation at height `h` exactly when the sequences of their truncations
at the positive heights are at distance at most `(1 / 2) ^ h` for `PiNat.dist`. -/
private theorem piNat_dist_truncate_le_iff {T S : LocallyFiniteTree} {h : ℕ} :
    PiNat.dist.dist (fun n ↦ T.truncate (n + 1)) (fun n ↦ S.truncate (n + 1)) ≤ (1 / 2 : ℝ) ^ h ↔
      T.truncate h = S.truncate h := by
  rw [← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
  refine ⟨fun H ↦ ?_, fun H i hi ↦ truncate_eq_truncate_of_le hi H⟩
  cases h with
  | zero => simp
  | succ h => exact H h h.lt_succ_self

/-- The local ultrametric on locally finite plane trees: `dist T S = (1 / 2) ^ h` for `T ≠ S`, where
`h` is the largest height at which `T` and `S` have the same truncation
(`TauCeti.LocallyFiniteTree.dist_eq_pow_iff`). It is Mathlib's distance `PiNat.dist` between the
sequences of truncations at the positive heights; the truncation at height `0` is the same for all
trees.

The topology is by definition the local topology, and the body is exposed for this reason. The
uniformity is not that of the product `List ℕ → ℕ`, so this is not a global instance. -/
@[expose, instance_reducible]
protected noncomputable def metricSpace : MetricSpace LocallyFiniteTree :=
  .ofDistTopology
    (fun T S ↦ PiNat.dist.dist (fun n ↦ T.truncate (n + 1)) (fun n ↦ S.truncate (n + 1)))
    (fun _ ↦ PiNat.dist_self _) (fun _ _ ↦ PiNat.dist_comm _ _)
    (fun _ _ _ ↦ PiNat.dist_triangle _ _ _)
    (fun s ↦ by
      rw [isOpen_iff_truncate]
      refine forall₂_congr fun T _ ↦ ⟨fun ⟨h, hs⟩ ↦ ⟨(1 / 2) ^ h, by positivity, fun S hS ↦
        hs S (piNat_dist_truncate_le_iff.1 hS.le).symm⟩, fun ⟨ε, hε, hs⟩ ↦ ?_⟩
      obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
      exact ⟨h, fun S hS ↦ hs S ((piNat_dist_truncate_le_iff.2 hS.symm).trans_lt hh)⟩)
    (fun T S hTS ↦ by
      exact eq_of_forall_truncate_eq fun h ↦
        piNat_dist_truncate_le_iff.1 (hTS.trans_le (by positivity)))

attribute [local instance] LocallyFiniteTree.metricSpace

variable {T S : LocallyFiniteTree} {h : ℕ}

/-- The topology of the local ultrametric is the local topology. -/
theorem toTopologicalSpace_metricSpace :
    LocallyFiniteTree.metricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (instTopologicalSpaceSubtype : TopologicalSpace LocallyFiniteTree) :=
  rfl

/-- The distance of two trees is Mathlib's distance `PiNat.dist` of the sequences of their
truncations at the positive heights. This is the definition of
`TauCeti.LocallyFiniteTree.metricSpace`. -/
private theorem dist_eq_piNat_dist (T S : LocallyFiniteTree) :
    dist T S = PiNat.dist.dist (fun n ↦ T.truncate (n + 1)) (fun n ↦ S.truncate (n + 1)) :=
  rfl

/-- Two trees are at distance at most `(1 / 2) ^ h` exactly when they have the same truncation at
height `h`. -/
theorem dist_le_pow_iff : dist T S ≤ (1 / 2) ^ h ↔ T.truncate h = S.truncate h := by
  rw [dist_eq_piNat_dist, piNat_dist_truncate_le_iff]

/-- All distances between trees are at most `1`. -/
theorem dist_le_one (T S : LocallyFiniteTree) : dist T S ≤ 1 := by
  simpa using dist_le_pow_iff (T := T) (S := S) (h := 0)

/-- Two trees are at distance less than `(1 / 2) ^ h` exactly when they have the same truncation at
height `h + 1`. -/
theorem dist_lt_pow_iff : dist T S < (1 / 2) ^ h ↔ T.truncate (h + 1) = S.truncate (h + 1) := by
  rw [← dist_le_pow_iff]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ hle.trans_lt
    (pow_lt_pow_right_of_lt_one₀ one_half_pos one_half_lt_one h.lt_succ_self)⟩
  rw [dist_eq_piNat_dist] at hlt
  exact dist_le_pow_iff.2 (PiNat.apply_eq_of_dist_lt hlt le_rfl)

/-- Two trees are at distance `(1 / 2) ^ h` exactly when `h` is the largest height at which they
have the same truncation. -/
theorem dist_eq_pow_iff :
    dist T S = (1 / 2) ^ h ↔
      T.truncate h = S.truncate h ∧ T.truncate (h + 1) ≠ S.truncate (h + 1) := by
  rw [← dist_le_pow_iff, ne_eq, ← dist_lt_pow_iff, not_lt, le_antisymm_iff]

/-- The distance of two different trees is `(1 / 2) ^ h`, where `h` is the supremum of the heights
at which they have the same truncation. For `T = S` every height is one of them, and the junk value
`0` of the supremum in `ℕ` would give the distance `1`. -/
theorem dist_eq_pow_sSup (hTS : T ≠ S) :
    dist T S = (1 / 2) ^ sSup {h : ℕ | T.truncate h = S.truncate h} := by
  have hbdd : BddAbove {h : ℕ | T.truncate h = S.truncate h} := by
    obtain ⟨n, hn⟩ := not_forall.1 (mt eq_of_forall_truncate_eq hTS)
    exact ⟨n, fun h hh ↦ not_lt.1 fun hnh ↦ hn (truncate_eq_truncate_of_le hnh.le hh)⟩
  exact dist_eq_pow_iff.2 ⟨Nat.sSup_mem ⟨0, by simp⟩ hbdd,
    fun h ↦ (Nat.lt_succ_self _).not_ge (le_csSup hbdd h)⟩

/-- The local metric is an ultrametric: `dist T U ≤ max (dist T S) (dist S U)`. This instance is
about the distance of `TauCeti.LocallyFiniteTree.metricSpace`, so it applies where that metric is a
local instance. -/
instance isUltrametricDist : IsUltrametricDist LocallyFiniteTree where
  dist_triangle_max T S U := by
    simpa only [dist_eq_piNat_dist] using PiNat.dist_triangle_nonarch _ _ _

/-- The closed ball of radius `(1 / 2) ^ h` around `T` is the set of trees with the truncation of
`T` at height `h`. -/
theorem closedBall_pow_eq (T : LocallyFiniteTree) (h : ℕ) :
    closedBall T ((1 / 2) ^ h) = {S | S.truncate h = T.truncate h} :=
  Set.ext fun _ ↦ dist_le_pow_iff

/-- The open ball of radius `(1 / 2) ^ h` around `T` is the set of trees with the truncation of `T`
at height `h + 1`. -/
theorem ball_pow_eq (T : LocallyFiniteTree) (h : ℕ) :
    ball T ((1 / 2) ^ h) = {S | S.truncate (h + 1) = T.truncate (h + 1)} :=
  Set.ext fun _ ↦ dist_lt_pow_iff

/-- The space of locally finite plane trees is complete for the local ultrametric. The uniformity is
given explicitly, since instance search finds that of the product `List ℕ → ℕ`. -/
protected theorem completeSpace :
    @CompleteSpace LocallyFiniteTree LocallyFiniteTree.metricSpace.toUniformSpace := by
  refine complete_of_cauchySeq_tendsto fun T hT ↦ ?_
  choose N hN using fun h : ℕ ↦ cauchySeq_iff'.1 hT ((1 / 2) ^ h) (by positivity)
  -- the degree at `u` is that of all the trees of index at least `N u.length`
  set d : List ℕ → ℕ := fun u ↦ (T (N u.length)).val u
  have hd (u : List ℕ) : ∀ᶠ n in atTop, (T n).val u = d u :=
    (eventually_ge_atTop (N u.length)).mono fun n hn ↦
      truncate_eq_truncate_iff.1 (dist_lt_pow_iff.1 (hN u.length n hn)) u u.length.lt_succ_self
  have hcanon : IsCanonical d := isCanonical_iff.2 fun u j hj ↦ by
    obtain ⟨n, hu, huj⟩ := ((hd u).and (hd (u ++ [j]))).exists
    rw [← hu] at hj
    rw [← huj, isCanonical_iff.1 (T n).property u j hj]
  exact ⟨⟨d, hcanon⟩, tendsto_nhds_iff_val.2 hd⟩

end TauCeti.LocallyFiniteTree
