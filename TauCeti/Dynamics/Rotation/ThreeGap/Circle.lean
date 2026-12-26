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
consecutive fractional parts `Int.fract (n * α)`, `n < N`, in `[0, 1)`, with the difference from
the largest one to `1` added by hand. This file identifies it with the picture it stands for. On the
circle `ℝ / ℤ`, the first `N` points `x, x + α, …, x + (N - 1) α` of an orbit of the rotation by `α`
form a finite set `O`, and `gaps α N` is the multiset of the distances `AddCircle.gapAfter O y`, in
the positive direction, from each `y ∈ O` to the next point of `O`. No gap is exceptional on the
circle: the last difference is the distance from the largest fractional part round to `0`. The
starting point `x` is arbitrary, since rotations preserve distances.

The open arcs between consecutive points of `O` partition its complement
(`AddCircle.iUnion_image_Ioo_gapAfter`, `AddCircle.pairwiseDisjoint_image_Ioo_gapAfter`), and
`gaps α N` is also the multiset of their volumes. So the three-gap theorem says that the first `N`
points of any orbit of any rotation cut the circle into arcs of at most three lengths.

## Main statements

* `TauCeti.Rotation.image_coe_orbitFract`: the points `Int.fract (n * α)`, `n < N`, represent the
  multiples `n • α`, `n < N`, on the circle.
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

/-- `map_gapAfter_orbit` for the orbit of `0`, with the points listed by their fractional parts. -/
private theorem map_gapAfter_coe_orbitFract (α : ℝ) (N : ℕ) :
    (orbitFract α N).val.map (fun y : ℝ ↦ gapAfter
      ((range N).image fun n : ℕ ↦ n • (α : UnitAddCircle)) (y : UnitAddCircle)) = gaps α N := by
  rw [gaps_eq_coe]
  refine (coe_zipWith_sub_sort_tail_append_singleton_eq_map _ _ fun y hy ↦ ?_).symm
  have hN : 0 < N := (mem_orbitFract.1 hy).elim fun _ h ↦ h.1.pos
  have hy01 := coe_orbitFract_subset_Ico α N hy
  -- Before the fractional part wraps round, it is reached at the time `t` itself.
  have key {t : ℝ} (ht : 0 < t) (hlt : y + t < 1)
      (hmem : (y : UnitAddCircle) + (t : UnitAddCircle) ∈
        ((range N).image fun n : ℕ ↦ n • (α : UnitAddCircle) : Set UnitAddCircle)) :
      y + t ∈ orbitFract α N := by
    rwa [← AddCircle.coe_add, mem_coe, coe_mem_image_nsmul_iff,
      Int.fract_eq_self.2 ⟨by linarith [hy01.1], hlt⟩] at hmem
  refine ⟨fun z hz ↦ IsLeast.gapAfter_eq ⟨⟨sub_pos.2 hz.1.2, ?_⟩, fun t ht ↦ ?_⟩,
    fun hmax ↦ IsLeast.gapAfter_eq ⟨⟨sub_pos.2 hy01.2, ?_⟩, fun t ht ↦ ?_⟩⟩
  · rw [← AddCircle.coe_add, add_sub_cancel, mem_coe, coe_mem_image_nsmul_iff,
      Int.fract_eq_self.2 (coe_orbitFract_subset_Ico α N hz.1.1)]
    exact hz.1.1
  · by_contra! h
    have hz1 : z < 1 := (coe_orbitFract_subset_Ico α N hz.1.1).2
    have := hz.2 ⟨key ht.1 (by linarith) ht.2, by simpa using ht.1⟩
    linarith
  · rw [← AddCircle.coe_add, add_sub_cancel, mem_coe, coe_mem_image_nsmul_iff, Int.fract_one]
    exact zero_mem_orbitFract α hN
  · by_contra! h
    have := hmax.2 (key ht.1 (by linarith) ht.2)
    linarith [ht.1]

/-- **The gaps are the distances between consecutive points of the orbit on the circle.** Let `O` be
the set of the first `N` points `x + n • α`, `n < N`, of the orbit of a point `x` of the circle
`ℝ / ℤ` under the rotation by `α`. Then `gaps α N` lists, for each `y ∈ O`, the distance from `y`
in the positive direction to the next point of `O`. -/
theorem map_gapAfter_orbit (x : UnitAddCircle) (α : ℝ) (N : ℕ) :
    ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)).val.map
      (gapAfter ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle))) = gaps α N := by
  have hx : ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)) =
      ((range N).image fun n : ℕ ↦ n • (α : UnitAddCircle)).image (x + ·) := by
    simp only [image_image, Function.comp_def]
  have hinj : Set.InjOn ((↑) : ℝ → UnitAddCircle) (orbitFract α N) :=
    (injOn_coe_Ico (1 : ℝ) 0).mono (by simpa using coe_orbitFract_subset_Ico α N)
  rw [← map_gapAfter_coe_orbitFract, hx, image_val_of_injOn (add_right_injective x).injOn,
    Multiset.map_map, coe_image]
  simp only [Function.comp_def, gapAfter_image_add_left]
  rw [← image_coe_orbitFract, image_val_of_injOn hinj, Multiset.map_map]
  simp only [Function.comp_def]

/-- **The gaps are the lengths of the arcs between consecutive points of the orbit.** Let `O` be the
set of the first `N` points of the orbit of `x` under the rotation by `α`. Then `gaps α N` lists,
for each `y ∈ O`, the volume of the open arc from `y` to the next point of `O`. -/
theorem map_volume_arc_orbit (x : UnitAddCircle) (α : ℝ) (N : ℕ) :
    ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)).val.map (fun y ↦ volume.real
      ((fun t : ℝ ↦ y + (t : UnitAddCircle)) '' Set.Ioo 0
        (gapAfter ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)) y))) = gaps α N := by
  rw [← map_gapAfter_orbit x]
  refine Multiset.map_congr rfl fun y _ ↦ ?_
  set g := gapAfter ((range N).image fun n : ℕ ↦ x + n • (α : UnitAddCircle)) y
  have hsub : Set.Ioo 0 g ⊆ Set.Ioc 0 (0 + 1) := fun t ht ↦
    ⟨ht.1, by simpa using ht.2.le.trans (gapAfter_le_period _ y)⟩
  rw [← Set.image_image (y + ·) ((↑) : ℝ → UnitAddCircle), Set.image_add_left, measureReal_def,
    measure_preimage_add, volume_image_coe measurableSet_Ioo hsub, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (gapAfter_nonneg _ y)]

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
