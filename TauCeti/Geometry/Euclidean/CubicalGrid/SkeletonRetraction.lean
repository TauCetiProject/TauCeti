/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Geometry.Euclidean.CubicalGrid.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.UnitInterval
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Interval.Set.ProjIcc
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The retraction onto the skeleton of a cubical grid

The deformation theorem of Federer and Fleming pushes a current onto the `j`-skeleton of the
cubical grid of side `ε` in `ℝⁿ` (`TauCeti.gridSkeleton ε j`, the points at least `n - j` of whose
coordinates lie in `εℤ`). The map that does this is discontinuous along the `(n - 1 - j)`-skeleton
of the dual grid, the points at least `j + 1` of whose coordinates are midpoints of intervals of
`εℤ`. Elsewhere it is only locally Lipschitz, so it is differentiable almost everywhere for Lebesgue
measure but not everywhere. This file constructs such a map by one explicit formula for all cubes
and proves the Lipschitz estimate for it, which also bounds its differential.

For `t ∈ ℝ` let `d(t)` be the distance to the nearest midpoint (`TauCeti.gridMidpointDist`), so
`0 ≤ d ≤ ε / 2`, with `d(t) = ε / 2` exactly on `εℤ`. For `x ∈ ℝⁿ` let `ρ(x)` be the `(j + 1)`-st
smallest of the numbers `d(x₁), …, d(xₙ)` (`TauCeti.gridDualDist`). This is the distance from `x` to
the dual skeleton in the sup norm of `ℝⁿ`; the Euclidean distance lies between `ρ(x)` and
`√(j + 1) ρ(x)`. The function `ρ` is `1`-Lipschitz, zero exactly on the dual skeleton and `ε / 2`
exactly on the `j`-skeleton. The retraction (`TauCeti.gridRetraction`) changes each coordinate `xᵢ =
c + u`, where `c` is the midpoint of its cell, to `c + (ε / 2) max(-1, min(1, u / ρ(x)))`. The
coordinates with `d(xᵢ) ≥ ρ(x)`, of which there are at least `n - j`, go to `εℤ`, so the image lies
in the `j`-skeleton. On the `j`-skeleton `ρ = ε / 2` and nothing moves. The formula preserves all
closed cells of the grid, and it is Lipschitz with constant `√n ε / m` where `ρ ≥ m`. So its
differential is at most `√n ε / ρ(x)`: the average of the `p`-th power of this bound over the
translates of the grid is finite for `p < j + 1`, see
`TauCeti.Geometry.Euclidean.CubicalGrid.Averaging`.

For `j ≥ n` the `j`-skeleton is all of `ℝⁿ` and there is nothing to construct, so `j : Fin n`.

## Main declarations

* `TauCeti.norm_toLp_gridStretch_sub_self_le`, `TauCeti.lipschitzOnWith_toLp_gridStretch`: the
  displacement bound and the Lipschitz estimate for the stretch of all coordinates with a radius
  which may depend on the point.
* `TauCeti.gridDualDist ε j`, with `TauCeti.lipschitzWith_gridDualDist`,
  `TauCeti.gridDualDist_eq_half_iff` and `TauCeti.gridDualDist_eq_zero_iff`: the sup-norm
  distance to the dual skeleton, its maximum set and its zero set.
* `TauCeti.gridRetraction ε j`, with `TauCeti.gridRetraction_mem_gridSkeleton` and
  `TauCeti.gridRetraction_of_mem_gridSkeleton`: the retraction onto the `j`-skeleton.
* `TauCeti.gridRetraction_apply_mem_Icc`, `TauCeti.lineMap_gridRetraction_mem_gridSkeleton`,
  `TauCeti.norm_gridRetraction_sub_self_le`: it preserves the closed cells, the straight-line
  homotopy to it preserves all skeleta, and it moves points by at most `√n ε / 2`.
* `TauCeti.lipschitzOnWith_gridRetraction`, `TauCeti.locallyLipschitzOn_gridRetraction`,
  `TauCeti.norm_fderiv_gridRetraction_le`: the Lipschitz
  estimate and the bound `√n ε / ρ(x)` for the differential.

## References

* H. Federer, *Geometric Measure Theory*, 4.2.6–4.2.9 (the cubical subdivision of `ℝⁿ` and the
  deformation theorem).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §4 (the deformation theorem).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-! ### Distance to the midpoints of the grid of the line -/

/-- The distance from `t` to the nearest midpoint `ε z + ε / 2`, `z ∈ ℤ`, of an interval of the
grid `εℤ`, as the norm of `t - ε / 2` in the circle `ℝ / εℤ`. It is
`|t - (ε z + ε / 2)|` when `ε z ≤ t ≤ ε (z + 1)` (`TauCeti.gridMidpointDist_eq_abs_sub`). -/
noncomputable def gridMidpointDist (ε t : ℝ) : ℝ := ‖((t - ε / 2 : ℝ) : AddCircle ε)‖

theorem gridMidpointDist_def (ε t : ℝ) :
    gridMidpointDist ε t = ‖((t - ε / 2 : ℝ) : AddCircle ε)‖ := (rfl)

variable {ε r r' s t : ℝ}

/-- The distance to the nearest grid midpoint is nonnegative. -/
theorem gridMidpointDist_nonneg (ε t : ℝ) : 0 ≤ gridMidpointDist ε t := norm_nonneg _

/-- No point is farther than half a side from the midpoints. -/
theorem gridMidpointDist_le (hε : 0 < ε) (t : ℝ) : gridMidpointDist ε t ≤ ε / 2 := by
  have h := AddCircle.norm_le_half_period ε hε.ne' (x := ((t - ε / 2 : ℝ) : AddCircle ε))
  rwa [abs_of_pos hε] at h

/-- The nearest-midpoint distance measured from the midpoint of any interval of the grid. -/
private theorem gridMidpointDist_eq_norm_coe_sub (ε t : ℝ) (z : ℤ) :
    gridMidpointDist ε t = ‖((t - (ε * z + ε / 2) : ℝ) : AddCircle ε)‖ := by
  have h : t - ε / 2 = t - (ε * z + ε / 2) + z • ε := by rw [zsmul_eq_mul]; ring
  rw [gridMidpointDist, h, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
    add_zero]

/-- On the interval `[ε z, ε (z + 1)]` the nearest midpoint is `ε z + ε / 2`. -/
theorem gridMidpointDist_eq_abs_sub {z : ℤ} (ht : t ∈ Icc (ε * z) (ε * (z + 1))) :
    gridMidpointDist ε t = |t - (ε * z + ε / 2)| := by
  have hε : 0 ≤ ε := by linarith [ht.1.trans ht.2]
  rcases hε.eq_or_lt with rfl | hε
  · simp [gridMidpointDist]
  rw [gridMidpointDist_eq_norm_coe_sub ε t z, (AddCircle.norm_coe_eq_abs_iff ε hε.ne').2]
  rw [abs_of_pos hε, abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

/-- The distance to the nearest grid midpoint is `1`-Lipschitz. -/
theorem abs_gridMidpointDist_sub_le (ε s t : ℝ) :
    |gridMidpointDist ε s - gridMidpointDist ε t| ≤ |s - t| := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, sub_sub_sub_cancel_right]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The nearest midpoint in terms of the integer part, for sides `ε` of any sign. -/
theorem gridMidpointDist_eq_abs_sub_floor (ε t : ℝ) :
    gridMidpointDist ε t = |t - (ε * ⌊t / ε⌋ + ε / 2)| := by
  rcases eq_or_ne ε 0 with rfl | hε
  · simp [gridMidpointDist]
  rw [gridMidpointDist_eq_norm_coe_sub ε t ⌊t / ε⌋, (AddCircle.norm_coe_eq_abs_iff ε hε).2]
  have h1 : t - (ε * ⌊t / ε⌋ + ε / 2) = ε * (Int.fract (t / ε) - 1 / 2) := by
    rw [← Int.self_sub_floor]; field
  have h2 : |Int.fract (t / ε) - 1 / 2| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [Int.fract_nonneg (t / ε)], by linarith [Int.fract_lt_one (t / ε)]⟩
  rw [h1, abs_mul]
  linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg ε)]

/-- The distance to the nearest grid midpoint is a `1`-Lipschitz function. -/
theorem lipschitzWith_gridMidpointDist (ε : ℝ) : LipschitzWith 1 (gridMidpointDist ε) :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by
    simpa [Real.dist_eq] using abs_gridMidpointDist_sub_le ε s t

/-- The distance to the nearest grid midpoint is continuous. -/
@[fun_prop]
theorem continuous_gridMidpointDist (ε : ℝ) : Continuous (gridMidpointDist ε) :=
  (lipschitzWith_gridMidpointDist ε).continuous

/-- The points farthest from the midpoints are the grid points. -/
theorem gridMidpointDist_eq_half_iff (hε : 0 < ε) :
    gridMidpointDist ε t = ε / 2 ↔ t ∈ AddSubgroup.zmultiples ε := by
  have ht := mem_Icc_mul_floor_div hε t
  rw [gridMidpointDist_eq_abs_sub ht, abs_eq (by positivity)]
  constructor
  · rintro (h | h)
    · exact AddSubgroup.mem_zmultiples_iff.2 ⟨⌊t / ε⌋ + 1, by push_cast [zsmul_eq_mul]; linarith⟩
    · exact AddSubgroup.mem_zmultiples_iff.2 ⟨⌊t / ε⌋, by push_cast [zsmul_eq_mul]; linarith⟩
  · rintro ⟨z, rfl⟩
    right
    simp [hε.ne', mul_comm]

/-- The distance to the midpoints vanishes exactly at the midpoints. -/
theorem gridMidpointDist_eq_zero_iff (ε t : ℝ) :
    gridMidpointDist ε t = 0 ↔ t - ε / 2 ∈ AddSubgroup.zmultiples ε := by
  rw [gridMidpointDist, norm_eq_zero, QuotientAddGroup.eq_zero_iff]

/-! ### Stretching the cells of the grid of the line -/

/-- The **stretch** of the grid `εℤ` with radius `r`: on every interval `[ε z, ε (z + 1)]` it
stretches the interval of radius `r` around the midpoint linearly onto the whole interval and
sends the two remaining pieces to the endpoints. -/
noncomputable def gridStretch (ε r t : ℝ) : ℝ :=
  ε * ⌊t / ε⌋ + ε / 2 +
    ε / 2 * projIcc (-1 : ℝ) 1 (by norm_num) ((t - (ε * ⌊t / ε⌋ + ε / 2)) / r)

theorem gridStretch_def (ε r t : ℝ) : gridStretch ε r t =
    ε * ⌊t / ε⌋ + ε / 2 +
      ε / 2 * projIcc (-1 : ℝ) 1 (by norm_num) ((t - (ε * ⌊t / ε⌋ + ε / 2)) / r) := (rfl)

/-- The stretch in terms of any closed cell of the grid containing the point. In particular the
formulas on two adjacent cells agree at their common endpoint. -/
theorem gridStretch_eq {z : ℤ} (hr : 0 < r) (hrε : r ≤ ε / 2)
    (ht : t ∈ Icc (ε * z) (ε * (z + 1))) :
    gridStretch ε r t =
      ε * z + ε / 2 +
        ε / 2 * projIcc (-1 : ℝ) 1 (by norm_num) ((t - (ε * z + ε / 2)) / r) := by
  have hε : 0 < ε := by linarith
  rcases ht.2.lt_or_eq with h | h
  · have hz : ⌊t / ε⌋ = z := by
      rw [Int.floor_eq_iff, le_div_iff₀' hε, div_lt_iff₀' hε]
      exact ⟨ht.1, h⟩
    rw [gridStretch, hz]
  · have hz : ⌊t / ε⌋ = z + 1 := by
      rw [h, mul_div_cancel_left₀ _ hε.ne']
      exact_mod_cast Int.floor_intCast (z + 1)
    have h1 : (t - (ε * ↑(z + 1) + ε / 2)) / r ≤ -1 := by
      rw [div_le_iff₀ hr, h]; push_cast; linarith
    have h2 : 1 ≤ (t - (ε * z + ε / 2)) / r := by
      rw [le_div_iff₀ hr, h]; linarith
    rw [gridStretch, hz, projIcc_of_le_left _ h1, projIcc_of_right_le _ h2]
    push_cast
    ring

/-- The stretch preserves every closed cell of the grid. -/
theorem gridStretch_mem_Icc {z : ℤ} (hr : 0 < r) (hrε : r ≤ ε / 2)
    (ht : t ∈ Icc (ε * z) (ε * (z + 1))) :
    gridStretch ε r t ∈ Icc (ε * z) (ε * (z + 1)) := by
  have : 0 < ε := by linarith
  rw [gridStretch_eq hr hrε ht]
  obtain ⟨h1, h2⟩ := (projIcc (-1 : ℝ) 1 (by norm_num) ((t - (ε * z + ε / 2)) / r)).property
  constructor <;> nlinarith

/-- The stretch of the largest radius `ε / 2` is the identity. -/
@[simp]
theorem gridStretch_half (hε : 0 < ε) (t : ℝ) : gridStretch ε (ε / 2) t = t := by
  have ht := mem_Icc_mul_floor_div hε t
  have h1 : (t - (ε * ⌊t / ε⌋ + ε / 2)) / (ε / 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith [ht.2]
  have h2 : -1 ≤ (t - (ε * ⌊t / ε⌋ + ε / 2)) / (ε / 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith [ht.1]
  rw [gridStretch, projIcc_of_mem _ ⟨h2, h1⟩]
  field

/-- The stretch fixes the grid points. -/
theorem gridStretch_of_mem_zmultiples (hr : 0 < r) (hrε : r ≤ ε / 2)
    (ht : t ∈ AddSubgroup.zmultiples ε) : gridStretch ε r t = t := by
  obtain ⟨z, rfl⟩ := ht
  have h1 : (ε * z - (ε * z + ε / 2)) / r ≤ -1 := by rw [div_le_iff₀ hr]; linarith
  simp only [zsmul_eq_mul, mul_comm (z : ℝ)]
  have : 0 < ε := by linarith
  rw [gridStretch_eq (z := z) hr hrε ⟨le_rfl, by nlinarith⟩, projIcc_of_le_left _ h1]
  ring

/-- The stretch of radius `r` sends a point at distance at least `r` from the midpoints to a grid
point. -/
theorem gridStretch_mem_zmultiples (hr : 0 < r) (h : r ≤ gridMidpointDist ε t) :
    gridStretch ε r t ∈ AddSubgroup.zmultiples ε := by
  rw [gridMidpointDist_eq_abs_sub_floor, le_abs] at h
  rw [gridStretch, AddSubgroup.mem_zmultiples_iff]
  rcases h with h | h
  · refine ⟨⌊t / ε⌋ + 1, ?_⟩
    rw [projIcc_of_right_le _ ((one_le_div hr).2 h)]
    push_cast [zsmul_eq_mul]; ring
  · refine ⟨⌊t / ε⌋, ?_⟩
    have h1 : (t - (ε * ⌊t / ε⌋ + ε / 2)) / r ≤ -1 := by rw [div_le_iff₀ hr]; linarith
    rw [projIcc_of_le_left _ h1]
    push_cast [zsmul_eq_mul]; ring

/-- The stretch moves points by at most half a side. -/
theorem abs_gridStretch_sub_self_le (hε : 0 < ε) (hr : 0 ≤ r) (t : ℝ) :
    |gridStretch ε r t - t| ≤ ε / 2 := by
  have ht := mem_Icc_mul_floor_div hε t
  rw [gridStretch]
  set u := t - (ε * ⌊t / ε⌋ + ε / 2) with hu
  have hu' : |u| ≤ ε / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have key : |ε / 2 * projIcc (-1 : ℝ) 1 (by norm_num) (u / r) - u| ≤ ε / 2 := by
    obtain ⟨h1, h2⟩ := (projIcc (-1 : ℝ) 1 (by norm_num) (u / r)).property
    obtain ⟨h3, h4⟩ := abs_le.1 hu'
    rcases le_total 0 u with h | h
    · have : 0 ≤ (projIcc (-1 : ℝ) 1 (by norm_num) (u / r) : ℝ) := by
        rw [coe_projIcc]
        exact le_max_of_le_right (le_min zero_le_one (by positivity))
      rw [abs_le]; constructor <;> nlinarith
    · have : (projIcc (-1 : ℝ) 1 (by norm_num) (u / r) : ℝ) ≤ 0 := by
        rw [coe_projIcc]
        exact max_le (by norm_num) (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg h hr))
      rw [abs_le]; constructor <;> nlinarith
  convert key using 2
  rw [hu]; ring

/-- For a fixed radius the stretch is Lipschitz, also across the cells of the grid. -/
private theorem gridStretch_sub_le (hr : 0 < r) (hrε : r ≤ ε / 2) (hst : s ≤ t) :
    |gridStretch ε r t - gridStretch ε r s| ≤ ε / (2 * r) * (t - s) := by
  have hε : 0 < ε := by linarith
  have cell {z : ℤ} {s t : ℝ} (hs : s ∈ Icc (ε * z) (ε * (z + 1)))
      (ht : t ∈ Icc (ε * z) (ε * (z + 1))) :
      |gridStretch ε r t - gridStretch ε r s| ≤ ε / (2 * r) * |t - s| := by
    rw [gridStretch_eq hr hrε hs, gridStretch_eq hr hrε ht, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ε / 2)]
    -- The projection to `[-1, 1]` is `1`-Lipschitz.
    refine (mul_le_mul_of_nonneg_left (abs_projIcc_sub_projIcc _) (by positivity)).trans_eq ?_
    rw [← sub_div, abs_div, abs_of_pos hr, sub_sub_sub_cancel_right]
    field
  have hs := mem_Icc_mul_floor_div hε s
  have ht := mem_Icc_mul_floor_div hε t
  rcases (Int.floor_mono (div_le_div_of_nonneg_right hst hε.le)).eq_or_lt with h | h
  · rw [← h] at ht
    simpa [abs_of_nonneg (sub_nonneg.2 hst)] using cell hs ht
  · -- Split at the grid points `ε (⌊s / ε⌋ + 1) ≤ ε ⌊t / ε⌋` between `s` and `t`.
    set m := ε * (⌊s / ε⌋ + 1 : ℝ) with hm
    set m' := ε * (⌊t / ε⌋ : ℝ) with hm'
    have hmm' : m ≤ m' := mul_le_mul_of_nonneg_left (by exact_mod_cast h) hε.le
    have hfm : gridStretch ε r m = m :=
      gridStretch_of_mem_zmultiples hr hrε ⟨⌊s / ε⌋ + 1, by simp [hm, mul_comm]⟩
    have hfm' : gridStretch ε r m' = m' :=
      gridStretch_of_mem_zmultiples hr hrε ⟨⌊t / ε⌋, by simp [hm', mul_comm]⟩
    have h1 := cell hs ⟨hs.1.trans hs.2, le_rfl⟩
    have h2 := cell ⟨le_rfl, ht.1.trans ht.2⟩ ht
    rw [hfm, abs_of_nonneg (sub_nonneg.2 hs.2)] at h1
    rw [hfm', abs_of_nonneg (sub_nonneg.2 ht.1)] at h2
    have h3 : m' - m ≤ ε / (2 * r) * (m' - m) :=
      le_mul_of_one_le_left (sub_nonneg.2 hmm') ((one_le_div (by positivity)).2 (by linarith))
    calc |gridStretch ε r t - gridStretch ε r s|
        = |(gridStretch ε r t - m') + (m' - m) + (m - gridStretch ε r s)| := by
          congr 1; ring
      _ ≤ |gridStretch ε r t - m'| + |m' - m| + |m - gridStretch ε r s| := abs_add_three _ _ _
      _ ≤ ε / (2 * r) * (t - m') + ε / (2 * r) * (m' - m) + ε / (2 * r) * (m - s) := by
          rw [abs_of_nonneg (sub_nonneg.2 hmm')]; gcongr
      _ = _ := by ring

/-- At a fixed point the stretch is Lipschitz in the radius. -/
private theorem abs_gridStretch_sub_radius_le (hε : 0 < ε) (hr : 0 < r) (hrr' : r ≤ r') (t : ℝ) :
    |gridStretch ε r t - gridStretch ε r' t| ≤ ε / (2 * r') * (r' - r) := by
  have hr' := hr.trans_le hrr'
  rw [gridStretch, gridStretch, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < ε / 2)]
  set u := t - (ε * ⌊t / ε⌋ + ε / 2)
  have h : u / r' = r / r' * (u / r) := by field
  rw [h]
  calc _ ≤ ε / 2 * (1 - r / r') := by
        gcongr
        exact abs_projIcc_sub_projIcc_mul_le (by positivity) ((div_le_one hr').2 hrr') _
    _ = ε / (2 * r') * (r' - r) := by field

/-- The stretch is jointly Lipschitz in the radius and the point, with constant `ε / (2 r)` for the
larger radius `r`. -/
theorem abs_gridStretch_sub_le (hr : 0 < r) (hr' : 0 < r') (hrε : r ≤ ε / 2) (hrε' : r' ≤ ε / 2)
    (s t : ℝ) :
    |gridStretch ε r s - gridStretch ε r' t| ≤ ε / (2 * max r r') * (|s - t| + |r - r'|) := by
  wlog h : r ≤ r' generalizing r r' s t
  · rw [abs_sub_comm, abs_sub_comm s, abs_sub_comm r, max_comm]
    exact this hr' hr hrε' hrε t s (le_of_not_ge h)
  have h1 : |gridStretch ε r' s - gridStretch ε r' t| ≤ ε / (2 * r') * |s - t| := by
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 hst)]
      exact gridStretch_sub_le hr' hrε' hst
    · rw [abs_of_nonneg (sub_nonneg.2 hst)]
      exact gridStretch_sub_le hr' hrε' hst
  have h2 := abs_gridStretch_sub_radius_le (by linarith : 0 < ε) hr h s
  rw [← abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm r'] at h2
  rw [max_eq_right h]
  linarith [abs_sub_le (gridStretch ε r s) (gridStretch ε r' s) (gridStretch ε r' t)]

/-! ### Stretching every coordinate with a variable radius -/

variable {n : ℕ} {j : Fin n} {x y : EuclideanSpace ℝ (Fin n)}

/-- Stretching every coordinate moves points of `ℝⁿ` by at most `√n ε / 2`, whatever the radius is.
-/
theorem norm_toLp_gridStretch_sub_self_le (hε : 0 < ε) (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (fun i ↦ gridStretch ε r (x i)) - x‖ ≤ √n * (ε / 2) :=
  (PiLp.norm_le_sqrt_card_mul_of_forall_norm_le fun i ↦ by
    simpa using abs_gridStretch_sub_self_le hε hr (x i)).trans_eq (by rw [Fintype.card_fin])

/-- **The Lipschitz estimate for the stretch with a variable radius**: stretching every coordinate
of `x` with a radius `ρ x` which is a `1`-Lipschitz function on a set `s`, with values in
`[m, ε / 2]` for some `m > 0`, is Lipschitz on `s` with constant `√n ε / m`. -/
theorem lipschitzOnWith_toLp_gridStretch {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {m : ℝ} (hm : 0 < m) (hρ : LipschitzOnWith 1 ρ s)
    (hρm : MapsTo ρ s (Icc m (ε / 2))) :
    LipschitzOnWith (√n * (ε / m)).toNNReal
      (fun x ↦ WithLp.toLp 2 fun i ↦ gridStretch ε (ρ x) (x i)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hε : 0 < ε := by linarith [(hρm hx).1, (hρm hx).2]
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, mul_assoc]
  refine (PiLp.norm_le_sqrt_card_mul_of_forall_norm_le fun i ↦ ?_).trans_eq
    (by rw [Fintype.card_fin])
  rw [Real.norm_eq_abs, PiLp.sub_apply]
  refine (abs_gridStretch_sub_le (hm.trans_le (hρm hx).1) (hm.trans_le (hρm hy).1) (hρm hx).2
    (hρm hy).2 (x i) (y i)).trans ?_
  have h1 : |x i - y i| ≤ dist x y := (Real.dist_eq _ _).symm.trans_le (PiLp.dist_apply_le x y i)
  have h2 : |ρ x - ρ y| ≤ dist x y := by
    simpa [Real.dist_eq] using hρ.dist_le_mul x hx y hy
  calc _ ≤ ε / (2 * m) * (dist x y + dist x y) := by
        gcongr
        exact le_max_of_le_left (hρm hx).1
    _ = ε / m * dist x y := by field

/-! ### The distance to the dual skeleton -/

/-- The **sup-norm distance to the dual skeleton** of the cubical grid of side `ε`: the `j`-th order
statistic, counted from `0`, of the distances of the coordinates of `x` to the midpoints of the grid
`εℤ`. It is not the Euclidean distance `Metric.infDist`, which lies between `gridDualDist ε j x` and
`√(j + 1) * gridDualDist ε j x`. It vanishes exactly on the `(n - 1 - j)`-skeleton of the dual grid,
the points at least `j + 1` of whose coordinates are midpoints (`TauCeti.gridDualDist_eq_zero_iff`),
and is maximal, equal to `ε / 2`, exactly on the `j`-skeleton (`TauCeti.gridDualDist_eq_half_iff`).
-/
noncomputable def gridDualDist (ε : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  orderStatistic j fun i ↦ gridMidpointDist ε (x i)

theorem gridDualDist_def (ε : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    gridDualDist ε j x = orderStatistic j fun i ↦ gridMidpointDist ε (x i) := (rfl)

/-- `r ≤ gridDualDist ε j x` exactly when at most `j` coordinates of `x` are at distance less than
`r` from the midpoints of the grid. -/
theorem le_gridDualDist_iff :
    r ≤ gridDualDist ε j x ↔
      (Finset.univ.filter fun i ↦ gridMidpointDist ε (x i) < r).card ≤ j := by
  rw [gridDualDist, ← not_lt, orderStatistic_lt_iff, not_lt]

/-- `gridDualDist ε j x < r` exactly when more than `j` coordinates of `x` are at distance less than
`r` from the midpoints of the grid. -/
theorem gridDualDist_lt_iff :
    gridDualDist ε j x < r ↔
      (j : ℕ) < (Finset.univ.filter fun i ↦ gridMidpointDist ε (x i) < r).card := by
  rw [gridDualDist, orderStatistic_lt_iff]

/-- `gridDualDist ε j x ≤ r` exactly when more than `j` coordinates of `x` are at distance at most
`r` from the midpoints of the grid. -/
theorem gridDualDist_le_iff :
    gridDualDist ε j x ≤ r ↔
      (j : ℕ) < (Finset.univ.filter fun i ↦ gridMidpointDist ε (x i) ≤ r).card := by
  rw [gridDualDist, orderStatistic_le_iff]

/-- The sup-norm distance to the dual skeleton is nonnegative. -/
theorem gridDualDist_nonneg (ε : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gridDualDist ε j x := by
  rw [gridDualDist, orderStatistic_def]
  exact gridMidpointDist_nonneg _ _

/-- The sup-norm distance to the dual skeleton is at most half a side. -/
theorem gridDualDist_le (hε : 0 < ε) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    gridDualDist ε j x ≤ ε / 2 := by
  rw [gridDualDist, orderStatistic_def]
  exact gridMidpointDist_le hε _

/-- The sup-norm distance to the dual skeleton is `1`-Lipschitz. -/
theorem lipschitzWith_gridDualDist (ε : ℝ) (j : Fin n) : LipschitzWith 1 (gridDualDist ε j) := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  rw [← sub_le_iff_le_add, le_gridDualDist_iff]
  refine le_trans (Finset.card_le_card fun i ↦ ?_)
    (le_gridDualDist_iff.1 (le_refl (gridDualDist ε j x)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := (abs_gridMidpointDist_sub_le ε (x i) (y i)).trans
    ((Real.dist_eq _ _).symm.trans_le (PiLp.dist_apply_le x y i))
  intro hi
  linarith [le_abs_self (gridMidpointDist ε (x i) - gridMidpointDist ε (y i))]

/-- The sup-norm distance to the dual skeleton is continuous. -/
@[fun_prop]
theorem continuous_gridDualDist (ε : ℝ) (j : Fin n) : Continuous (gridDualDist ε j) :=
  (lipschitzWith_gridDualDist ε j).continuous

/-- The sup-norm distance to the dual skeleton is maximal exactly on the `j`-skeleton. -/
theorem gridDualDist_eq_half_iff (hε : 0 < ε) :
    gridDualDist ε j x = ε / 2 ↔ x ∈ gridSkeleton ε j := by
  classical
  have h : (Finset.univ.filter fun i ↦ gridMidpointDist ε (x i) < ε / 2) = (gridCoords ε x)ᶜ := by
    ext i
    simp [← gridMidpointDist_eq_half_iff hε, (gridMidpointDist_le hε _).lt_iff_ne]
  rw [← (gridDualDist_le hε j x).ge_iff_eq, le_gridDualDist_iff, h, Finset.card_compl,
    Fintype.card_fin, mem_gridSkeleton_iff_le_card_gridCoords]
  omega

/-- The sup-norm distance to the dual skeleton vanishes exactly on the `(n - 1 - j)`-skeleton of the
grid translated by `(ε / 2, …, ε / 2)`. -/
theorem gridDualDist_eq_zero_iff :
    gridDualDist ε j x = 0 ↔
      x - WithLp.toLp 2 (fun _ ↦ ε / 2) ∈ gridSkeleton ε (n - 1 - j) := by
  classical
  rw [← (gridDualDist_nonneg ε j x).ge_iff_eq', gridDualDist_le_iff,
    mem_gridSkeleton_iff_le_card_gridCoords]
  have h : (Finset.univ.filter fun i ↦ gridMidpointDist ε (x i) ≤ 0) =
      gridCoords ε (x - WithLp.toLp 2 (fun _ ↦ ε / 2)) := by
    ext i
    simp [(gridMidpointDist_nonneg _ _).ge_iff_eq', gridMidpointDist_eq_zero_iff]
  rw [h]
  have := j.isLt
  omega

/-! ### The retraction onto the skeleton -/

/-- The **retraction onto the `j`-skeleton** of the cubical grid of side `ε` in `ℝⁿ`, away from the
dual skeleton: every coordinate of `x` is stretched within its cell with radius the sup-norm
distance `TauCeti.gridDualDist ε j x` of `x` to the dual skeleton. At a point of the dual skeleton
its value is irrelevant. -/
noncomputable def gridRetraction (ε : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ gridStretch ε (gridDualDist ε j x) (x i)

@[simp]
theorem gridRetraction_apply (ε : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gridRetraction ε j x i = gridStretch ε (gridDualDist ε j x) (x i) := (rfl)

/-- Off the dual skeleton, the retraction takes values in the `j`-skeleton. -/
theorem gridRetraction_mem_gridSkeleton (hx : 0 < gridDualDist ε j x) :
    gridRetraction ε j x ∈ gridSkeleton ε j := by
  classical
  refine mem_gridSkeleton.2 ⟨(Finset.univ.filter fun i ↦
    gridMidpointDist ε (x i) < gridDualDist ε j x)ᶜ, ?_, fun i hi ↦ ?_⟩
  · have := le_gridDualDist_iff.1 (le_refl (gridDualDist ε j x))
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · rw [gridRetraction_apply]
    exact gridStretch_mem_zmultiples hx (by simpa using hi)

/-- The retraction is the identity on the `j`-skeleton. -/
theorem gridRetraction_of_mem_gridSkeleton (hε : 0 < ε) (hx : x ∈ gridSkeleton ε j) :
    gridRetraction ε j x = x := by
  ext i
  rw [gridRetraction_apply, (gridDualDist_eq_half_iff hε).2 hx, gridStretch_half hε]

/-- The retraction preserves every closed cell of the grid, of any dimension: if the `i`-th
coordinate of `x` lies in `[ε z, ε (z + 1)]`, so does that of its image. -/
theorem gridRetraction_apply_mem_Icc (hx : 0 < gridDualDist ε j x) {i : Fin n} {z : ℤ}
    (hi : x i ∈ Icc (ε * z) (ε * (z + 1))) :
    gridRetraction ε j x i ∈ Icc (ε * z) (ε * (z + 1)) := by
  have hε : 0 ≤ ε := by linarith [hi.1.trans hi.2]
  rcases hε.eq_or_lt with rfl | hε
  · simp [gridStretch]
  · rw [gridRetraction_apply]
    exact gridStretch_mem_Icc hx (gridDualDist_le hε j x) hi

/-- The retraction fixes the coordinates that are multiples of `ε`. -/
theorem gridRetraction_apply_of_mem_zmultiples (hε : 0 < ε) (hx : 0 < gridDualDist ε j x)
    {i : Fin n} (hi : x i ∈ AddSubgroup.zmultiples ε) : gridRetraction ε j x i = x i := by
  rw [gridRetraction_apply]
  exact gridStretch_of_mem_zmultiples hx (gridDualDist_le hε j x) hi

/-- The retraction, and the straight-line homotopy to it, preserve every skeleton of the grid. -/
theorem lineMap_gridRetraction_mem_gridSkeleton (hε : 0 < ε) (hx : 0 < gridDualDist ε j x) {m : ℕ}
    (hm : x ∈ gridSkeleton ε m) (t : ℝ) :
    AffineMap.lineMap x (gridRetraction ε j x) t ∈ gridSkeleton ε m := by
  obtain ⟨S, hS, hxS⟩ := mem_gridSkeleton.1 hm
  refine mem_gridSkeleton.2 ⟨S, hS, fun i hi ↦ ?_⟩
  have h : AffineMap.lineMap x (gridRetraction ε j x) t i = x i := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      gridRetraction_apply_of_mem_zmultiples hε hx (hxS i hi)]
    ring
  rw [h]
  exact hxS i hi

/-- The retraction moves points by at most `√n ε / 2`, half the diameter of a cube of the grid. -/
theorem norm_gridRetraction_sub_self_le (hε : 0 < ε) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gridRetraction ε j x - x‖ ≤ √n * (ε / 2) :=
  norm_toLp_gridStretch_sub_self_le hε (gridDualDist_nonneg ε j x) x

/-- **The Lipschitz estimate for the retraction**: on the points at sup-norm distance at
least `m > 0` from the dual skeleton its Lipschitz constant is at most `√n ε / m`. -/
theorem lipschitzOnWith_gridRetraction (hε : 0 < ε) (j : Fin n) {m : ℝ} (hm : 0 < m) :
    LipschitzOnWith (√n * (ε / m)).toNNReal (gridRetraction ε j) {x | m ≤ gridDualDist ε j x} :=
  lipschitzOnWith_toLp_gridStretch hm (lipschitzWith_gridDualDist ε j).lipschitzOnWith
    fun x hx ↦ ⟨hx, gridDualDist_le hε j x⟩

/-- The retraction is locally Lipschitz off the dual skeleton. -/
theorem locallyLipschitzOn_gridRetraction (hε : 0 < ε) (j : Fin n) :
    LocallyLipschitzOn {x | 0 < gridDualDist ε j x} (gridRetraction ε j) := fun _ hx ↦
  ⟨_, _, mem_nhdsWithin_of_mem_nhds
    ((continuous_gridDualDist ε j).continuousAt.eventually_const_le (half_lt_self hx)),
    lipschitzOnWith_gridRetraction hε j (half_pos hx)⟩

/-- The retraction is continuous off the dual skeleton. -/
theorem continuousOn_gridRetraction (hε : 0 < ε) (j : Fin n) :
    ContinuousOn (gridRetraction ε j) {x | 0 < gridDualDist ε j x} :=
  (locallyLipschitzOn_gridRetraction hε j).continuousOn

/-- **The differential of the retraction** is bounded by `√n ε / ρ(x)`, where `ρ(x)` is
`TauCeti.gridDualDist ε j x`. This is a bound on Mathlib's `fderiv`, which is `0` at the points off
the dual skeleton at which the retraction is not differentiable. -/
theorem norm_fderiv_gridRetraction_le (hε : 0 < ε) (hx : 0 < gridDualDist ε j x) :
    ‖fderiv ℝ (gridRetraction ε j) x‖ ≤ √n * (ε / gridDualDist ε j x) := by
  have h : ∀ᶠ m in 𝓝[<] gridDualDist ε j x,
      ‖fderiv ℝ (gridRetraction ε j) x‖ ≤ √n * (ε / m) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with m hm hm0
    have hm0 : 0 < m := hm0
    have hU : {y | m ≤ gridDualDist ε j y} ∈ 𝓝 x :=
      (continuous_gridDualDist ε j).continuousAt.eventually_const_le hm
    refine (norm_fderiv_le_of_lipschitzOn ℝ hU
      (lipschitzOnWith_gridRetraction hε j hm0)).trans_eq ?_
    exact Real.coe_toNNReal _ (by positivity)
  refine ge_of_tendsto (Tendsto.mono_left ?_ nhdsWithin_le_nhds) h
  exact (tendsto_const_nhds.div tendsto_id hx.ne').const_mul _

end TauCeti
