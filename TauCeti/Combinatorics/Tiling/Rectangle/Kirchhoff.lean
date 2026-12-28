/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Harmonic
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Combinatorics.Tiling.Rectangle.Poles

/-!
# Kirchhoff's laws for the Smith network of a rectangle tiling

Use the level of a segment as a potential on the Smith network of a finite rectangle tiling. The
wire of a tile of width `a` and height `b` has conductance `a / b` and potential drop `b`, so it
carries the current `a`, downwards. The current leaving a segment is therefore the total width of
the tiles hanging below it minus the total width of the tiles standing on it
(`TauCeti.RectTiling.sum_smithCond_mul_level_sub`).

* `TauCeti.RectTiling.harmonicAt_level` is **Kirchhoff's node law**: strictly between the bottom
  and the top edge the two total widths agree, so the level is harmonic there.
* `TauCeti.RectTiling.sum_cond_mul_level_sub_eq_W` is the **total current**: the top edge sends
  out the current `W`, the width of the rectangle. The bottom edge absorbs the same current
  (`TauCeti.RectTiling.sum_cond_mul_level_sub_eq_neg_W`).
* `TauCeti.RectTiling.sum_mul_eq_W_mul_H` is the **area identity**: the areas of the tiles add up
  to the area of the rectangle. Electrically, the area `a * b` of a tile is the power dissipated
  in its wire, and the total power is the potential drop `H` times the total current `W`.

The geometric content is that the tiles hanging below a segment have pairwise disjoint horizontal
ranges, as do the tiles standing on it, and that strictly between the two edges of the rectangle
both families cover the same part of `[0, W)`
(`TauCeti.RectTiling.biUnion_Ico_topOf_eq_biUnion_Ico_bottomOf`). At an edge the ranges cover all of
`[0, W)`. Total widths are then compared by Lebesgue measure.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, (1.21), p. 314, and (1.23), p. 315.
* B. Blander and D. Lo, *Tilings*, University of Washington REU notes (1997),
  `sites.math.washington.edu/~reu/papers/1997/lo/lo.pdf`, Theorem 2.1, p. 4, for
  the node law, and the proof of Theorem 2.2, p. 5, for the currents at the two edges.
-/

public section

noncomputable section

open Set MeasureTheory

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι)

/-! ### The horizontal ranges of the tiles at a segment -/

/-- The horizontal range of each tile lies in the horizontal range `[0, W)` of the rectangle. -/
private theorem Ico_x_subset_Ico_W (i : ι) : Ico (D.x i) (D.x i + D.a i) ⊆ Ico 0 D.W :=
  Ico_subset_Ico (D.x_nonneg i) (D.x_add_a_le i)

/-- If the top side of one tile is at the height of the bottom side of another, and the horizontal
ranges of the two tiles share a point, then these two sides lie on the same segment. -/
private theorem topOf_eq_bottomOf_of_mem_Ico {j k : ι} {u : ℝ}
    (hj : u ∈ Ico (D.x j) (D.x j + D.a j)) (hk : u ∈ Ico (D.x k) (D.x k + D.a k))
    (h : D.y j + D.b j = D.y k) : D.topOf j = D.bottomOf k := by
  rw [← segment_true, ← segment_false]
  exact D.segment_eq_of_sidesMeet
    (D.sidesMeet_iff.2 ⟨by simpa using h, hj.1.trans hk.2.le, hk.1.trans hj.2.le⟩)

/-- Tiles whose top sides lie on one segment have pairwise disjoint horizontal ranges. -/
theorem pairwiseDisjoint_Ico_topOf (p : D.SmithVertex) :
    {i | D.topOf i = p}.PairwiseDisjoint fun i => Ico (D.x i) (D.x i + D.a i) := by
  intro i hi j hj hij
  refine disjoint_left.2 fun u hui huj => ?_
  have hlevel : D.y i + D.b i = D.y j + D.b j := by
    rw [← level_topOf, ← level_topOf, hi, hj]
  refine (D.pairwise_disjoint_Ico_prod_Ioc hij).notMem_of_mem_left (a := (u, D.y i + D.b i))
    ⟨hui, lt_add_of_pos_right _ (D.b_pos i), le_rfl⟩ ⟨huj, ?_, hlevel.le⟩
  exact hlevel ▸ lt_add_of_pos_right _ (D.b_pos j)

/-- Tiles whose bottom sides lie on one segment have pairwise disjoint horizontal ranges. -/
theorem pairwiseDisjoint_Ico_bottomOf (p : D.SmithVertex) :
    {i | D.bottomOf i = p}.PairwiseDisjoint fun i => Ico (D.x i) (D.x i + D.a i) := by
  intro i hi j hj hij
  refine disjoint_left.2 fun u hui huj => hij ?_
  have hlevel : D.y i = D.y j := by rw [← level_bottomOf, ← level_bottomOf, hi, hj]
  exact D.eq_of_mem_tile hui huj ⟨le_rfl, lt_add_of_pos_right _ (D.b_pos i)⟩
    ⟨hlevel.ge, hlevel ▸ lt_add_of_pos_right _ (D.b_pos j)⟩

/-- At a segment strictly between the bottom and the top edge, the tiles below the segment and
the tiles above it cover the same horizontal range. -/
theorem biUnion_Ico_topOf_eq_biUnion_Ico_bottomOf [Finite ι] {p : D.SmithVertex}
    (h0 : 0 < D.level p) (hH : D.level p < D.H) :
    ⋃ i ∈ {i | D.topOf i = p}, Ico (D.x i) (D.x i + D.a i) =
      ⋃ i ∈ {i | D.bottomOf i = p}, Ico (D.x i) (D.x i + D.a i) := by
  refine Subset.antisymm (iUnion₂_subset ?_) (iUnion₂_subset ?_)
  · rintro j rfl u hu
    rw [level_topOf] at h0 hH
    -- The tile containing the point of the segment above `u` starts at the segment: otherwise
    -- it would share this point with `j` when both are closed at the top.
    obtain ⟨k, huk, hk⟩ := D.exists_mem_tile (D.Ico_x_subset_Ico_W j hu) ⟨h0.le, hH⟩
    have hjk : D.y j + D.b j = D.y k := by
      refine hk.1.antisymm' (not_lt.1 fun hlt => ?_)
      have hne : j ≠ k := by rintro rfl; exact lt_irrefl _ hk.2
      exact (D.pairwise_disjoint_Ico_prod_Ioc hne).notMem_of_mem_left (a := (u, D.y j + D.b j))
        ⟨hu, lt_add_of_pos_right _ (D.b_pos j), le_rfl⟩ ⟨huk, hlt, hk.2.le⟩
    exact mem_biUnion (x := k) (D.topOf_eq_bottomOf_of_mem_Ico hu huk hjk).symm huk
  · rintro k rfl u hu
    rw [level_bottomOf] at h0 hH
    -- The tile closed at the top containing this point ends at the segment: otherwise it would
    -- share the point with `k`.
    obtain ⟨j, huj, hj⟩ := D.exists_mem_Ico_prod_Ioc (D.Ico_x_subset_Ico_W k hu) ⟨h0, hH.le⟩
    have hjk : D.y j + D.b j = D.y k := by
      refine hj.2.antisymm' (not_lt.1 fun hlt => ?_)
      obtain rfl := D.eq_of_mem_tile huj hu ⟨hj.1.le, hlt⟩
        ⟨le_rfl, lt_add_of_pos_right _ (D.b_pos k)⟩
      exact lt_irrefl _ hj.1
    exact mem_biUnion (x := j) (D.topOf_eq_bottomOf_of_mem_Ico huj hu hjk) huj

/-! ### Total widths -/

variable [Fintype ι]

/-- The total width of tiles with pairwise disjoint horizontal ranges is the length of the union
of these ranges. -/
private theorem sum_a_eq_volume_real {P : ι → Prop} [DecidablePred P]
    (hP : {i | P i}.PairwiseDisjoint fun i => Ico (D.x i) (D.x i + D.a i)) :
    ∑ i with P i, D.a i = volume.real (⋃ i ∈ {i | P i}, Ico (D.x i) (D.x i + D.a i)) := by
  have h := measureReal_biUnion_finset (μ := volume) (s := Finset.univ.filter P)
    (by simpa using hP) fun _ _ => measurableSet_Ico
  simpa [(D.a_pos _).le] using h.symm

/-- Tiles whose horizontal ranges are pairwise disjoint and cover `[0, W)` have total width `W`. -/
private theorem sum_a_eq_W_of_subset {P : ι → Prop} [DecidablePred P]
    (hP : {i | P i}.PairwiseDisjoint fun i => Ico (D.x i) (D.x i + D.a i))
    (hcov : Ico 0 D.W ⊆ ⋃ i ∈ {i | P i}, Ico (D.x i) (D.x i + D.a i)) :
    ∑ i with P i, D.a i = D.W := by
  have h : ⋃ i ∈ {i | P i}, Ico (D.x i) (D.x i + D.a i) = Ico 0 D.W :=
    Subset.antisymm (iUnion₂_subset fun i _ => D.Ico_x_subset_Ico_W i) hcov
  rw [D.sum_a_eq_volume_real hP, h, Real.volume_real_Ico_of_le D.W_pos.le, sub_zero]

/-- The tiles below a segment strictly between the bottom and the top edge have the same total
width as the tiles above it. -/
theorem sum_a_topOf_eq_sum_a_bottomOf {p : D.SmithVertex} (h0 : 0 < D.level p)
    (hH : D.level p < D.H) :
    ∑ i with D.topOf i = p, D.a i = ∑ i with D.bottomOf i = p, D.a i := by
  rw [D.sum_a_eq_volume_real (D.pairwiseDisjoint_Ico_topOf p),
    D.sum_a_eq_volume_real (D.pairwiseDisjoint_Ico_bottomOf p),
    D.biUnion_Ico_topOf_eq_biUnion_Ico_bottomOf h0 hH]

/-- The tiles touching the top edge have total width `W`. -/
theorem sum_a_topOf_eq_W {p : D.SmithVertex} (hp : D.level p = D.H) :
    ∑ i with D.topOf i = p, D.a i = D.W := by
  refine D.sum_a_eq_W_of_subset (D.pairwiseDisjoint_Ico_topOf p) fun u hu => ?_
  obtain ⟨j, huj, hj⟩ := D.exists_mem_Ico_prod_Ioc hu ⟨D.H_pos, le_rfl⟩
  exact mem_biUnion (x := j) ((D.level_eq_H_iff ((D.y_add_b_le j).antisymm hj.2)).1 hp).symm huj

/-- The tiles touching the bottom edge have total width `W`. -/
theorem sum_a_bottomOf_eq_W {p : D.SmithVertex} (hp : D.level p = 0) :
    ∑ i with D.bottomOf i = p, D.a i = D.W := by
  refine D.sum_a_eq_W_of_subset (D.pairwiseDisjoint_Ico_bottomOf p) fun u hu => ?_
  obtain ⟨j, huj, hj⟩ := D.exists_mem_tile hu ⟨le_rfl, D.H_pos⟩
  exact mem_biUnion (x := j) ((D.level_eq_zero_iff (hj.1.antisymm (D.y_nonneg j))).1 hp).symm huj

/-! ### Currents -/

/-- A sum over the segments weighted by the conductances at `p` is a sum over the tiles with a
side on `p`: each contributes its aspect ratio times the value at its other segment. -/
theorem sum_smithCond_mul (p : D.SmithVertex) (f : D.SmithVertex → ℝ) :
    ∑ q, D.smithCond p q * f q =
      ∑ i with D.topOf i = p, D.aspectRatio i * f (D.bottomOf i) +
        ∑ i with D.bottomOf i = p, D.aspectRatio i * f (D.topOf i) := by
  simp_rw [smithCond_def, add_mul, Finset.sum_add_distrib, downwardCond_def]
  congr 1
  · simp_rw [← Finset.filter_filter]
    exact sum_sum_filter_mul_eq_sum_mul_comp (fun _ _ => Finset.mem_univ _) D.aspectRatio f
  · simp_rw [and_comm (b := D.bottomOf _ = p), ← Finset.filter_filter]
    exact sum_sum_filter_mul_eq_sum_mul_comp (fun _ _ => Finset.mem_univ _) D.aspectRatio f

/-- The conductance from `p` down to `q` times the drop of the level from `p` to `q` is the total
width of the tiles from `p` down to `q`. -/
theorem downwardCond_mul_level_sub (p q : D.SmithVertex) :
    D.downwardCond p q * (D.level p - D.level q) =
      ∑ i with D.topOf i = p ∧ D.bottomOf i = q, D.a i := by
  rw [downwardCond_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hi
  rw [aspectRatio_apply, level_topOf, level_bottomOf, add_sub_cancel_left,
    div_mul_cancel₀ _ (D.b_pos i).ne']

/-- With the level as potential, the current leaving a segment is the total width of the tiles
below the segment minus the total width of the tiles above it. -/
theorem sum_smithCond_mul_level_sub (p : D.SmithVertex) :
    ∑ q, D.smithCond p q * (D.level p - D.level q) =
      ∑ i with D.topOf i = p, D.a i - ∑ i with D.bottomOf i = p, D.a i := by
  rw [D.sum_smithCond_mul p fun q => D.level p - D.level q, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_ <;>
    rw [← (Finset.mem_filter.1 hi).2, aspectRatio_apply, level_topOf, level_bottomOf]
  · rw [add_sub_cancel_left, div_mul_cancel₀ _ (D.b_pos i).ne']
  · rw [sub_add_cancel_left, mul_neg, div_mul_cancel₀ _ (D.b_pos i).ne']

/-- **Kirchhoff's node law.** The level is harmonic for the Smith network at every segment
strictly between the bottom and the top edge. -/
theorem harmonicAt_level (p : D.SmithVertex) (h0 : 0 < D.level p) (hH : D.level p < D.H) :
    D.smithNetwork.HarmonicAt D.level p := by
  have h := D.sum_smithCond_mul_level_sub p
  rw [D.sum_a_topOf_eq_sum_a_bottomOf h0 hH, sub_self, ← neg_eq_zero,
    ← Finset.sum_neg_distrib] at h
  simpa [ElectricalNetwork.harmonicAt_def, ← mul_neg] using h

/-- **The total current.** With the level as potential, the top edge sends out the current `W`,
the width of the rectangle. -/
theorem sum_cond_mul_level_sub_eq_W {i₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) :
    ∑ q, D.smithNetwork.cond (D.topOf i₀) q * (D.level (D.topOf i₀) - D.level q) = D.W := by
  have hlevel : D.level (D.topOf i₀) = D.H := by rw [level_topOf, hi₀]
  -- No tile stands on the top edge.
  have hempty : ∑ i with D.bottomOf i = D.topOf i₀, D.a i = 0 := by
    refine Finset.sum_eq_zero fun i hi => absurd (D.y_add_b_le i) (not_le.2 ?_)
    rw [← hlevel, ← (Finset.mem_filter.1 hi).2, level_bottomOf]
    exact lt_add_of_pos_right _ (D.b_pos i)
  simp_rw [smithNetwork_cond]
  rw [sum_smithCond_mul_level_sub, D.sum_a_topOf_eq_W hlevel, hempty, sub_zero]

/-- With the level as potential, the bottom edge absorbs the current `W`, the width of the
rectangle. -/
theorem sum_cond_mul_level_sub_eq_neg_W {j₀ : ι} (hj₀ : D.y j₀ = 0) :
    ∑ q, D.smithNetwork.cond (D.bottomOf j₀) q * (D.level (D.bottomOf j₀) - D.level q) =
      -D.W := by
  have hlevel : D.level (D.bottomOf j₀) = 0 := by rw [level_bottomOf, hj₀]
  -- No tile hangs below the bottom edge.
  have hempty : ∑ i with D.topOf i = D.bottomOf j₀, D.a i = 0 := by
    refine Finset.sum_eq_zero fun i hi => absurd (D.y_nonneg i) (not_le.2 ?_)
    rw [← hlevel, ← (Finset.mem_filter.1 hi).2, level_topOf]
    exact lt_add_of_pos_right _ (D.b_pos i)
  simp_rw [smithNetwork_cond]
  rw [sum_smithCond_mul_level_sub, D.sum_a_bottomOf_eq_W hlevel, hempty, zero_sub]

/-! ### The area identity -/

/-- **The area identity.** The areas of the tiles add up to the area of the rectangle. -/
theorem sum_mul_eq_W_mul_H : ∑ i, D.a i * D.b i = D.W * D.H := by
  obtain ⟨i₀, hi₀⟩ := D.exists_y_add_b_eq_H
  have hlevel : D.level (D.topOf i₀) = D.H := by rw [level_topOf, hi₀]
  -- Collect the potential drops of the wires at the segments; only the top edge contributes.
  calc ∑ i, D.a i * D.b i
      = ∑ i, D.a i * D.level (D.topOf i) - ∑ i, D.a i * D.level (D.bottomOf i) := by
        simp_rw [← Finset.sum_sub_distrib, ← mul_sub, level_topOf, level_bottomOf,
          add_sub_cancel_left]
    _ = ∑ p, (∑ i with D.topOf i = p, D.a i - ∑ i with D.bottomOf i = p, D.a i) * D.level p := by
        simp_rw [sub_mul, Finset.sum_sub_distrib,
          sum_sum_filter_mul_eq_sum_mul_comp (fun _ _ => Finset.mem_univ _) D.a D.level]
    _ = D.W * D.H := by
        rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (D.topOf i₀)) fun p _ hp => ?_, hlevel,
          ← sum_smithCond_mul_level_sub]
        · simpa only [smithNetwork_cond] using
            congrArg (· * D.H) (D.sum_cond_mul_level_sub_eq_W hi₀)
        rcases (D.level_nonneg p).eq_or_lt' with h0 | h0
        · rw [h0, mul_zero]
        · rw [D.sum_a_topOf_eq_sum_a_bottomOf h0
            ((D.level_le_H p).lt_of_ne (mt (D.level_eq_H_iff hi₀).1 hp)), sub_self, zero_mul]

end RectTiling

end TauCeti
