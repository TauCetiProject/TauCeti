/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.DepthFirstWalk
public import TauCeti.Combinatorics.Tree.Plane.Mirror
public import TauCeti.Data.List.AddressDist
public import TauCeti.Topology.MetricSpace.CodedTree
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.UnitInterval

/-!
# The contour function of a plane tree

The contour of a plane tree `t` with `n` vertices is the sequence `C_0, …, C_{2(n - 1)}` of the
depths of the vertices visited by the depth-first walk around `t`. The contour function
`TauCeti.PlaneTree.contourFunction t` is the continuous function on `[0, 1]` that interpolates it
linearly and runs at speed `2(n - 1)`; the walk is at its step `k` at the time
`TauCeti.PlaneTree.contourTime t k = k / (2(n - 1))`.

As a coding function, the contour function has the metric of the tree in its pseudometric
`TauCeti.codingDist`: if the walk visits `u` at the step `j` and `v` at the step `k`, the minimum
of the contour function between the two times is the depth of the most recent common ancestor of
`u` and `v`, so the two times are at distance `|u| + |v| - 2 |u ∧ v|`, the number of edges between
`u` and `v`. Between two steps the walk crosses one edge, so every time is at distance at most `1`
from the time of a step.

## Main results

* `TauCeti.PlaneTree.contourFunction_contourTime`: the contour function has the value `C_k` at the
  time of the step `k`; both are `0` for a step `k` past the end of the walk.
* `TauCeti.PlaneTree.norm_contourFunction`, `TauCeti.PlaneTree.iSup_contourFunction`: the norm of
  the contour function, which is its largest value, is the height of the tree.
* `TauCeti.PlaneTree.contourFunction_mirror`: the contour function of the mirror image of a tree is
  the contour function run backwards.
* `TauCeti.PlaneTree.abs_interpolate_contour_sub_contourFunction_apply_le`,
  `TauCeti.PlaneTree.dist_interpolate_contour_contourFunction_le`: the comparison with the contour
  run at speed `2 n`, two steps for each vertex, after a delay of `d` steps.
* `TauCeti.PlaneTree.codingMin_contourFunction`, `TauCeti.PlaneTree.codingDist_contourFunction`:
  the minimum of the contour function between the times of two steps, and their distance.
* `TauCeti.PlaneTree.codingDist_contourFunction_le_one_of_mem_Icc`,
  `TauCeti.PlaneTree.exists_codingDist_contourFunction_le_one`: two times in the same step are at
  distance at most `1`, and every time is at distance at most `1` from the time of a step.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249, for the
  contour function, and §2.2, p. 277, for the tree that it codes.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, proof of Theorem 3.9, p. 21.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  modules `BGW.Tree.ContourInterpolation` and `BGW.ContinuumTrees.ContourCoding`: an earlier
  formalization of the contour function, of the times of its steps and of its pseudometric at the
  times of first visits. Here the pseudometric is computed at any two steps of the walk, from
  minima of general piecewise linear functions. The module `BGW.StableTrees.ExactContourMirror`
  has an earlier formalization of the effect of the mirror image, `contourLin_mirror`, on the
  contour in its integer clock. The module `BGW.ContinuumTrees.ContourAdapters` has the contour run
  at speed `2 n` without delay, `paperContourFunction`, and bounds its distance to the contour
  function by the oscillation of the latter over times `1 / n` (`norm_paperContourFunction_sub_le`).
  Here the delay is arbitrary and the bound is a constant.
-/

public noncomputable section

open Set unitInterval

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-- The contour function of a plane tree with `n` vertices: the linear interpolation of its contour
`C_0, …, C_{2(n - 1)}`, run on `[0, 1]` at speed `2(n - 1)`. -/
def contourFunction (t : PlaneTree α) : C(I, ℝ) :=
  interpolate (2 * (t.size - 1)) fun k ↦ t.contour.getD k 0

/-- The time `k / (2(n - 1))` at which the depth-first walk around a tree with `n` vertices, run on
`[0, 1]` at constant speed, is at its step `k`. It is `1` from the last step `2(n - 1)` on, except
for a tree with one vertex, where it is `0`. -/
def contourTime (t : PlaneTree α) (k : ℕ) : I :=
  projIcc 0 1 zero_le_one ((k : ℝ) / (2 * (t.size - 1) : ℕ))

/-- The contour function is the interpolation at speed `2(n - 1)` of the contour. -/
theorem contourFunction_eq_interpolate (t : PlaneTree α) :
    t.contourFunction = interpolate (2 * (t.size - 1)) fun k ↦ (t.contour.getD k 0 : ℝ) :=
  (rfl)

/-- The defining formula of `contourTime`. -/
theorem contourTime_def (t : PlaneTree α) (k : ℕ) :
    t.contourTime k = projIcc 0 1 zero_le_one ((k : ℝ) / (2 * (t.size - 1) : ℕ)) :=
  (rfl)

/-- At speed `2(n - 1)`, the step `k ≤ 2(n - 1)` is reached at the time `contourTime t k`. -/
theorem mul_contourTime {t : PlaneTree α} {k : ℕ} (hk : k ≤ 2 * (t.size - 1)) :
    ((2 * (t.size - 1) : ℕ) : ℝ) * t.contourTime k = k := by
  rw [contourTime_def, natCast_mul_projIcc_div hk]

/-- The walk starts at the time `0`. -/
@[simp]
theorem contourTime_zero (t : PlaneTree α) : t.contourTime 0 = 0 := by
  simp [contourTime_def]

/-- From the last step on the time is `1`, unless the tree has only one vertex. -/
theorem contourTime_of_le {t : PlaneTree α} (ht : 1 < t.size) {k : ℕ}
    (hk : 2 * (t.size - 1) ≤ k) : t.contourTime k = 1 := by
  have hN : (0 : ℝ) < (2 * (t.size - 1) : ℕ) := by exact_mod_cast (by omega : 0 < 2 * (t.size - 1))
  rw [contourTime_def, projIcc_of_right_le _ ((one_le_div hN).2 (by exact_mod_cast hk))]
  exact Set.Icc.mk_one _

/-- For a tree with one vertex, all steps are at the time `0`. -/
@[simp]
theorem contourTime_eq_zero {t : PlaneTree α} (ht : t.size = 1) (k : ℕ) : t.contourTime k = 0 := by
  simp [contourTime_def, ht]

/-- The steps after the last one are at the same time as the last one. -/
private theorem contourTime_min (t : PlaneTree α) (k : ℕ) :
    t.contourTime (min k (2 * (t.size - 1))) = t.contourTime k := by
  rcases le_total k (2 * (t.size - 1)) with hk | hk
  · rw [min_eq_left hk]
  rcases (Nat.succ_le_of_lt t.size_pos).eq_or_lt with ht | ht
  · rw [contourTime_eq_zero ht.symm, contourTime_eq_zero ht.symm]
  · rw [min_eq_right hk, contourTime_of_le ht hk, contourTime_of_le ht le_rfl]

/-- The time of the step `k`, multiplied by the speed `2(n - 1)`, is the smaller of `k` and
`2(n - 1)`: it is `k` up to the last step, and `2(n - 1)` for all the steps after it. -/
theorem mul_contourTime_eq_min (t : PlaneTree α) (k : ℕ) :
    ((2 * (t.size - 1) : ℕ) : ℝ) * t.contourTime k = (min k (2 * (t.size - 1)) : ℕ) := by
  rw [← contourTime_min, mul_contourTime (min_le_right _ _)]

/-- At the steps after the last one, the walk is at the root, as at the last one. -/
private theorem contourAddresses_getD_min (t : PlaneTree α) (k : ℕ) :
    t.contourAddresses.getD (min k (2 * (t.size - 1))) [] = t.contourAddresses.getD k [] := by
  rcases le_total k (2 * (t.size - 1)) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk, contourAddresses_getD_of_le hk, contourAddresses_getD_of_le le_rfl]

/-- The contour function has the value `C_k` at the time of the step `k`. -/
@[simp]
theorem contourFunction_contourTime (t : PlaneTree α) (k : ℕ) :
    t.contourFunction (t.contourTime k) = t.contour.getD k 0 := by
  rw [← contourTime_min, contourFunction_eq_interpolate,
    interpolate_apply_of_mul_eq _ (mul_contourTime (min_le_right _ _)), contour_getD,
    contourAddresses_getD_min, contour_getD]

/-- The contour function is nonnegative. -/
theorem contourFunction_nonneg (t : PlaneTree α) (s : I) : 0 ≤ t.contourFunction s := by
  rw [contourFunction_eq_interpolate]
  exact le_interpolate_apply (j := 0) (k := 2 * (t.size - 1)) (fun _ _ ↦ Nat.cast_nonneg _)
    (Nat.cast_zero.trans_le (mul_nonneg (Nat.cast_nonneg _) s.property.1))
    (mul_le_of_le_one_right (Nat.cast_nonneg _) s.property.2)

/-- The contour function starts at height `0`. -/
@[simp]
theorem contourFunction_apply_zero (t : PlaneTree α) : t.contourFunction 0 = 0 := by
  rw [← contourTime_zero t, contourFunction_contourTime, contour_getD]
  cases t
  simp

/-- The contour function ends at height `0`. -/
@[simp]
theorem contourFunction_apply_one (t : PlaneTree α) : t.contourFunction 1 = 0 := by
  rw [contourFunction_eq_interpolate,
    interpolate_apply_of_mul_eq (k := 2 * (t.size - 1)) _ (by simp),
    contour_getD_of_le le_rfl, Nat.cast_zero]

/-- The contour function of a tree with one vertex is `0`. -/
@[simp]
theorem contourFunction_leaf (a : α) : (leaf a).contourFunction = 0 := by
  ext s
  rw [contourFunction_eq_interpolate, interpolate_apply_of_mul_eq (k := 0) _ (by simp)]
  simp

/-- The largest value of the contour function is the height of the tree. -/
@[simp]
theorem norm_contourFunction (t : PlaneTree α) : ‖t.contourFunction‖ = t.height := by
  refine le_antisymm (norm_interpolate_le fun k _ ↦ ?_) ?_
  · rw [Nat.abs_cast, contour_getD]
    exact_mod_cast length_le_height (t.contourAddresses_getD_mem_vertices k)
  · obtain ⟨u, hu, hlen⟩ := t.exists_mem_vertices_length_eq_height
    have h := t.contourFunction.norm_coe_le_norm (t.contourTime (t.contourAddresses.idxOf u))
    rwa [contourFunction_contourTime, contour_getD_idxOf hu, hlen, Real.norm_natCast] at h

/-- The largest value of the contour function is the height of the tree, stated as a supremum. -/
@[simp]
theorem iSup_contourFunction (t : PlaneTree α) : ⨆ s, t.contourFunction s = t.height := by
  rw [← ContinuousMap.norm_eq_iSup_of_nonneg t.contourFunction_nonneg, norm_contourFunction]

/-- **The contour function of the mirror image** of a tree is its contour function run
backwards. -/
theorem contourFunction_mirror (t : PlaneTree α) :
    t.mirror.contourFunction = t.contourFunction.comp ⟨σ, continuous_symm⟩ := by
  rw [contourFunction_eq_interpolate, contourFunction_eq_interpolate, interpolate_comp_symm,
    size_mirror]
  refine interpolate_congr fun k hk ↦ ?_
  have ht := t.size_pos
  rw [contour_mirror, List.getD_reverse _ (by rw [length_contour]; omega), length_contour,
    show 2 * t.size - 1 - 1 - k = 2 * (t.size - 1) - k by omega]

/-- **The contour at speed `2 n`.** For a tree with `n` vertices, run the contour on `[0, 1]` at
speed `2 n`, after waiting `d` steps at the root, and let it stay at the root once the walk is over.
At the time `s` this path differs from the contour function, which runs at speed `2(n - 1)`, by at
most `|2 s - d|`. For `d = 0` the step `k` is at the time `k / (2 n)`, and for `d = 1` it is at the
time `(k + 1) / (2 n)`. -/
theorem abs_interpolate_contour_sub_contourFunction_apply_le (t : PlaneTree α) (d : ℕ) (s : I) :
    |interpolate (2 * t.size) (fun k ↦ (t.contour.getD (k - d) 0 : ℝ)) s - t.contourFunction s| ≤
      |2 * (s : ℝ) - d| := by
  have hstep (k : ℕ) : |(t.contour.getD (k + 1) 0 : ℝ) - t.contour.getD k 0| ≤ 1 := by
    exact_mod_cast t.abs_contour_getD_succ_sub_le_one k
  have hsize : ((2 * t.size : ℕ) : ℝ) * s - d - (2 * (t.size - 1) : ℕ) * s = 2 * s - d := by
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt t.size_pos)]
    ring
  have h := abs_interpolate_comp_sub_apply_sub_interpolate_apply_le
    (f := fun k ↦ (t.contour.getD k 0 : ℝ)) hstep (2 * t.size) (2 * (t.size - 1)) d s
  rwa [hsize, one_mul, ← contourFunction_eq_interpolate] at h

/-- For a tree with `n` vertices, the contour run at speed `2 n` after waiting `d` steps at the root
is at uniform distance at most `max d (2 - d)` from the contour function. This bound is `1` for
`d = 1`, its smallest value, and `2` without delay. -/
theorem dist_interpolate_contour_contourFunction_le (t : PlaneTree α) (d : ℕ) :
    dist (interpolate (2 * t.size) fun k ↦ (t.contour.getD (k - d) 0 : ℝ)) t.contourFunction ≤
      max (d : ℝ) (2 - d) := by
  refine (ContinuousMap.dist_le (le_max_of_le_left d.cast_nonneg)).2 fun s ↦
    (t.abs_interpolate_contour_sub_contourFunction_apply_le d s).trans <| abs_le.2 ⟨?_, ?_⟩
  · linarith [s.property.1, le_max_left (d : ℝ) (2 - d)]
  · linarith [s.property.2, le_max_right (d : ℝ) (2 - d)]

/-- If the walk visits `u` at the step `j` and `v` at the step `k`, the minimum of the contour
function between the times of these steps is the length of the longest common prefix of `u` and `v`,
the depth of their most recent common ancestor. -/
theorem codingMin_contourFunction (t : PlaneTree α) (j k : ℕ) :
    codingMin t.contourFunction (t.contourTime j) (t.contourTime k) =
      (t.contourAddresses.getD j []).commonPrefixLength (t.contourAddresses.getD k []) := by
  wlog hjk : j ≤ k generalizing j k
  · rw [codingMin_comm, this k j (le_of_not_ge hjk), List.commonPrefixLength_comm]
  have h := Nat.mono_cast (α := ℝ) |>.map_isLeast
    (t.isLeast_contour_Icc (min_le_min_right (2 * (t.size - 1)) hjk))
  rw [image_image, contourAddresses_getD_min, contourAddresses_getD_min] at h
  rw [← contourTime_min t j, ← contourTime_min t k, contourFunction_eq_interpolate]
  exact codingMin_interpolate h (mul_contourTime (min_le_right _ _))
    (mul_contourTime (min_le_right _ _))

/-- If the walk visits `u` at the step `j` and `v` at the step `k`, the times of these steps are at
distance `|u| + |v| - 2 |u ∧ v|` for the pseudometric coded by the contour function, the number of
edges between `u` and `v`. -/
theorem codingDist_contourFunction (t : PlaneTree α) (j k : ℕ) :
    codingDist t.contourFunction (t.contourTime j) (t.contourTime k) =
      (t.contourAddresses.getD j []).addressDist (t.contourAddresses.getD k []) := by
  rw [codingDist_def, codingMin_contourFunction, contourFunction_contourTime,
    contourFunction_contourTime, contour_getD, contour_getD, sub_eq_iff_eq_add]
  exact_mod_cast (List.addressDist_add_two_mul_commonPrefixLength _ _).symm

/-- Two times in the same step of the walk are at distance at most `1` for the pseudometric coded by
the contour function: between them the walk moves along at most one edge. -/
theorem codingDist_contourFunction_le_one_of_mem_Icc (t : PlaneTree α) {k : ℕ} {s r : I}
    (hs : ((2 * (t.size - 1) : ℕ) : ℝ) * s ∈ Icc (k : ℝ) (k + 1))
    (hr : ((2 * (t.size - 1) : ℕ) : ℝ) * r ∈ Icc (k : ℝ) (k + 1)) :
    codingDist t.contourFunction s r ≤ 1 := by
  rw [contourFunction_eq_interpolate, codingDist_interpolate_of_mem_Icc _ hs hr]
  have h : |((2 * (t.size - 1) : ℕ) : ℝ) * s - (2 * (t.size - 1) : ℕ) * r| ≤ 1 :=
    abs_le.2 ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.1]⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans
    (by exact_mod_cast t.abs_contour_getD_succ_sub_le_one k)

/-- Every time is at distance at most `1` from the time of a step of the walk, for the pseudometric
coded by the contour function. -/
theorem exists_codingDist_contourFunction_le_one (t : PlaneTree α) (s : I) :
    ∃ k ≤ 2 * (t.size - 1), codingDist t.contourFunction s (t.contourTime k) ≤ 1 := by
  set N := 2 * (t.size - 1)
  have hk : ⌊(N : ℝ) * s⌋₊ ≤ N := Nat.floor_le_of_le
    (mul_le_of_le_one_right N.cast_nonneg s.property.2)
  obtain ⟨hle, hlt⟩ := natCast_mul_mem_Ico_floor N s
  exact ⟨_, hk, t.codingDist_contourFunction_le_one_of_mem_Icc ⟨hle, hlt.le⟩
    (by rw [mul_contourTime hk]; simp)⟩

end PlaneTree

end TauCeti
