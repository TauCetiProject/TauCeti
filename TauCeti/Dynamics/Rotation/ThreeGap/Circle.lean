/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Rotation.ThreeGap.Basic
public import TauCeti.MeasureTheory.Measure.AddCircle
public import TauCeti.Topology.Instances.AddCircle.GapAfter

/-!
# The three-gap theorem on the circle

`TauCeti.Rotation.gaps α N` is defined through real numbers: it lists the differences of
consecutive fractional parts `Int.fract (n * α)`, `n < N`, in `[0, 1)`, and for `N > 0` also the
difference from the largest one to `1`, added by hand. This file identifies it with the picture it
stands for. On the circle `ℝ / ℤ`, the first `N` points `x, x + α, …, x + (N - 1) α` of an orbit of
the rotation by `α` form a finite set `O`, and `gaps α N` is the multiset of the distances
`AddCircle.gapAfter O y`, in the positive direction, from each `y ∈ O` to the next point of `O`. No
gap is exceptional on the circle: for `N > 0`, the last difference is the distance from the largest
fractional part round to `0`. The starting point `x` is arbitrary, since rotations preserve
distances.

For `N > 0`, the open arcs between consecutive points of `O` partition its complement
(`AddCircle.iUnion_image_Ioo_gapAfter`, `AddCircle.pairwiseDisjoint_image_Ioo_gapAfter`). For every
`N`, `gaps α N` is also the multiset of the volumes of these arcs; for `N = 0` there are no points
and no arcs, and both this multiset and the multiset of distances are empty, as is `gaps α 0`. So
the three-gap theorem says that the first `N` points of any orbit of any rotation cut the circle
into arcs of at most three lengths.

## Main statements

* `TauCeti.Rotation.image_coe_orbitFract`: the points `Int.fract (n * α)`, `n < N`, represent the
  multiples `n • α`, `n < N`, on the circle.
* `TauCeti.Rotation.gapAfter_orbit_of_isLeast`, `TauCeti.Rotation.gapAfter_orbit_of_isGreatest`: the
  distance from the orbit point `x + y`, `y ∈ orbitFract α N`, to the next is `z - y` for the least
  `z ∈ orbitFract α N` above `y`, and `1 - y` when `y` is the largest.
* `TauCeti.Rotation.map_gapAfter_orbit`: `gaps α N` is the multiset of distances from each of the
  first `N` points of an orbit to the next.
* `TauCeti.Rotation.map_volume_arc_orbit`: `gaps α N` is the multiset of volumes of the arcs between
  consecutive points.
* `TauCeti.Rotation.card_image_gapAfter_orbit_le_three`: the three-gap theorem on the circle.

## References

* F. M. Liang, *A short proof of the 3d distance theorem*, Discrete Math. 28 (1979), 325–326.
* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §3.
-/

public section

open AddCircle Finset MeasureTheory

namespace TauCeti

namespace Rotation

variable [DecidableEq UnitAddCircle] {α : ℝ} {N : ℕ}

/-- The fractional parts `Int.fract (n * α)`, `n < N`, represent the first `N` multiples of `α` on
the circle. -/
theorem image_coe_orbitFract (α : ℝ) (N : ℕ) :
    (orbitFract α N).image ((↑) : ℝ → UnitAddCircle) =
      (range N).image fun n : ℕ ↦ n • (α : UnitAddCircle) := by
  ext z
  simp only [mem_image, mem_orbitFract, mem_range]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by rw [coe_fract, ← nsmul_eq_mul, AddCircle.coe_nsmul]⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨_, ⟨n, hn, rfl⟩, by rw [coe_fract, ← nsmul_eq_mul, AddCircle.coe_nsmul]⟩

/-- A real number represents one of the first `N` multiples of `α` on the circle exactly when its
fractional part is one of the points `Int.fract (n * α)`, `n < N`. -/
theorem coe_mem_image_nsmul_iff {r : ℝ} :
    (r : UnitAddCircle) ∈ (range N).image (fun n : ℕ ↦ n • (α : UnitAddCircle)) ↔
      Int.fract r ∈ orbitFract α N := by
  rw [← image_coe_orbitFract, mem_image]
  refine ⟨?_, fun h ↦ ⟨_, h, coe_fract r⟩⟩
  rintro ⟨y, hy, hyr⟩
  have hy' := coe_orbitFract_subset_Ico α N hy
  rwa [← (coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hy')
    (by simp [Int.fract_lt_one])).1 (hyr.trans (coe_fract r).symm)]

/-- The first `N` points of the orbit of `x`, as the translate by `x` of the points represented by
`Int.fract (n * α)`, `n < N`. -/
private theorem coe_image_orbit (x : UnitAddCircle) (α : ℝ) (N : ℕ) :
    ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle) : Set UnitAddCircle) =
      (x + ·) '' (((↑) : ℝ → UnitAddCircle) '' (orbitFract α N : Set ℝ)) := by
  rw [← coe_image, image_coe_orbitFract, ← coe_image, image_image]
  rfl

/-- **The gap after a point of the orbit that is not the last one.** The first `N` points of the
orbit of `x` under the rotation by `α` are `x + y` for the fractional parts `y` in `orbitFract α N`.
If `z` is the least of these above `y`, then the distance from `x + y` to the next of the first `N`
points is `z - y`. -/
theorem gapAfter_orbit_of_isLeast (x : UnitAddCircle) {y z : ℝ} (hy : 0 ≤ y)
    (hz : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi y) z) :
    gapAfter ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle))
      (x + (y : UnitAddCircle)) = z - y := by
  rw [coe_image_orbit, gapAfter_image_add_left]
  exact gapAfter_image_coe_of_isLeast (by simpa using coe_orbitFract_subset_Ico α N) hy hz

/-- **The gap after the last point of the orbit.** If `y` is the largest of the fractional parts in
`orbitFract α N`, then the distance from `x + y` to the next of the first `N` points of the orbit of
`x` under the rotation by `α`, which is `x` itself, is `1 - y`. -/
theorem gapAfter_orbit_of_isGreatest (x : UnitAddCircle) {y : ℝ}
    (hy : IsGreatest (orbitFract α N : Set ℝ) y) :
    gapAfter ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle))
      (x + (y : UnitAddCircle)) = 1 - y := by
  have hN : 0 < N := (mem_orbitFract.1 hy.1).elim fun _ h ↦ h.1.pos
  have h0 : IsLeast (orbitFract α N : Set ℝ) 0 :=
    ⟨zero_mem_orbitFract α hN, fun _ hv ↦ (coe_orbitFract_subset_Ico α N hv).1⟩
  rw [coe_image_orbit, gapAfter_image_add_left, gapAfter_image_coe_of_isGreatest (a := 0)
    (by simpa using coe_orbitFract_subset_Ico α N) h0 hy, zero_add]

/-- **The gaps are the distances between consecutive points of the orbit on the circle.** Let `O` be
the set of the first `N` points `x + n • α`, `n < N`, of the orbit of a point `x` of the circle
`ℝ / ℤ` under the rotation by `α`. Then `gaps α N` lists, for each `y ∈ O`, the distance from `y`
in the positive direction to the next point of `O`. -/
theorem map_gapAfter_orbit (x : UnitAddCircle) (α : ℝ) (N : ℕ) :
    ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)).val.map
      (gapAfter ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle))) = gaps α N := by
  have hinj : Set.InjOn (fun y : ℝ ↦ x + (y : UnitAddCircle)) (orbitFract α N) :=
    (add_right_injective x).comp_injOn
      ((injOn_coe_Ico (1 : ℝ) 0).mono (by simpa using coe_orbitFract_subset_Ico α N))
  have hO : ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)) =
      (orbitFract α N).image fun y : ℝ ↦ x + (y : UnitAddCircle) := by
    rw [← coe_inj, coe_image_orbit, Set.image_image, coe_image]
  rw [gaps_eq_coe, coe_zipWith_sub_sort_tail_append_singleton_eq_map _ _ fun y hy ↦
    ⟨fun _ hz ↦ gapAfter_orbit_of_isLeast x (coe_orbitFract_subset_Ico α N hy).1 hz,
      fun hmax ↦ gapAfter_orbit_of_isGreatest x hmax⟩]
  conv_lhs => enter [2]; rw [hO]
  rw [image_val_of_injOn hinj, Multiset.map_map]
  rfl

/-- **The gaps are the lengths of the arcs between consecutive points of the orbit.** Let `O` be the
set of the first `N` points of the orbit of `x` under the rotation by `α`. Then `gaps α N` lists,
for each `y ∈ O`, the volume of the open arc from `y` to the next point of `O`. -/
theorem map_volume_arc_orbit (x : UnitAddCircle) (α : ℝ) (N : ℕ) :
    ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)).val.map (fun y ↦ volume.real
      ((fun t : ℝ ↦ y + (t : UnitAddCircle)) '' Set.Ioo 0
        (gapAfter ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)) y))) = gaps α N := by
  rw [← map_gapAfter_orbit x]
  exact Multiset.map_congr rfl fun y _ ↦ volume_real_image_Ioo_gapAfter _ y

/-- **The three-gap theorem on the circle.** Let `O` be the set of the first `N` points of the
orbit of a point `x` of the circle `ℝ / ℤ` under the rotation by a point `a`. The distances from
the points of `O`, in the positive direction, to the next point of `O` take at most three values. -/
theorem card_image_gapAfter_orbit_le_three (x a : UnitAddCircle) (N : ℕ) :
    #(((range N).image fun n : ℕ ↦ x + n • a).image
      (gapAfter ((range N).image fun n : ℕ ↦ x + n • a))) ≤ 3 := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a
  have h := card_toFinset_gaps_le_three α N
  rwa [← map_gapAfter_orbit x] at h

end Rotation

end TauCeti
