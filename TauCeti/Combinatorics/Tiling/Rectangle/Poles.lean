/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Combinatorics.Tiling.Rectangle.Segment

/-!
# The poles of a rectangle tiling

For a finite tiling of the rectangle `[0, W) × [0, H)`, this file shows that the segments
at the top and bottom edges are the two poles of the Smith network:

* `TauCeti.RectTiling.level_poles`: every segment lies at a level in `[0, H]`, and the only
  segments at the levels `H` and `0` are the two poles described next;
* `TauCeti.RectTiling.level_eq_H_iff`: the only segment at level `H` is the top segment of a
  tile touching the top edge;
* `TauCeti.RectTiling.level_eq_zero_iff`: the only segment at level `0` is the bottom segment
  of a tile touching the bottom edge;
* `TauCeti.RectTiling.segmentSet_topOf_of_y_add_b_eq_H` and
  `TauCeti.RectTiling.segmentSet_bottomOf_of_y_eq_zero`: as sets of points, these two segments are
  the whole top edge `[0, W] × {H}` and the whole bottom edge `[0, W] × {0}`;
* `TauCeti.RectTiling.exists_topOf_eq_of_level_pos`: every segment strictly above the bottom
  edge carries the top side of some tile. Following this tile down to its bottom side lowers
  the level by its height, so every segment is joined to the bottom edge by a chain of tiles.

Tiles touching the top and the bottom edge exist, by `TauCeti.RectTiling.exists_y_add_b_eq_H`
and `TauCeti.RectTiling.exists_y_eq_zero`.

The key geometric input is `TauCeti.RectTiling.iUnion_Ico_prod_Ioc`: in a finite tiling, the
tiles closed at the top instead of the bottom also cover `[0, W) × (0, H]`. Just below any
height `h > 0` there is a gap containing none of the finitely many top heights of the tiles, so
the tile containing a point of that gap reaches at least up to `h`. Finiteness is needed: tiles
`[0, W) × [h - 1/n, h - 1/(n + 1))` stacked below `h` leave no tile that reaches `h`.

Both edge statements reduce to the connectedness of `[0, W)`. The sides at the height of the edge
cover it, and a connected set covered by horizontal sides lies on a single segment
(`TauCeti.RectTiling.isComponentFamily_segmentSet`).

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §1.1, p. 313.
-/

public section

noncomputable section

open Set Filter Topology Function

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι)

/-! ### Tiles closed at the top -/

/-- In a finite tiling, the tiles closed at the top instead of the bottom cover exactly the
rectangle closed at the top instead of the bottom. Together with
`TauCeti.RectTiling.pairwise_disjoint_Ico_prod_Ioc`, they partition it. -/
theorem iUnion_Ico_prod_Ioc [Finite ι] :
    ⋃ i, Ico (D.x i) (D.x i + D.a i) ×ˢ Ioc (D.y i) (D.y i + D.b i) = Ico 0 D.W ×ˢ Ioc 0 D.H := by
  refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
  · rintro ⟨u, v⟩ ⟨⟨hu, hu'⟩, hv, hv'⟩
    exact ⟨⟨(D.x_nonneg i).trans hu, hu'.trans_le (D.x_add_a_le i)⟩,
      (D.y_nonneg i).trans_lt hv, hv'.trans (D.y_add_b_le i)⟩
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  -- Choose `w < v` above every top height of a tile below `v`, and above `0`.
  have hev : ∀ᶠ w in 𝓝[<] v, 0 < w ∧ ∀ k, D.y k + D.b k < v → D.y k + D.b k < w := by
    refine ((eventually_gt_nhds hv.1).filter_mono nhdsWithin_le_nhds).and
      (eventually_all.2 fun k => ?_)
    by_cases hk : D.y k + D.b k < v
    · exact ((eventually_gt_nhds hk).filter_mono nhdsWithin_le_nhds).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ hk' => absurd hk' hk
  obtain ⟨w, ⟨hw0, hwk⟩, hwv⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨j, huj, hwj⟩ := D.exists_mem_tile hu ⟨hw0.le, (mem_Iio.1 hwv).trans_le hv.2⟩
  refine mem_iUnion.2 ⟨j, huj, hwj.1.trans_lt hwv, not_lt.1 fun hlt => ?_⟩
  exact (hwk j hlt).not_ge hwj.2.le

/-- In a finite tiling, every point of `[0, W) × (0, H]` lies in some tile closed at the top
instead of the bottom. -/
theorem exists_mem_Ico_prod_Ioc [Finite ι] {u v : ℝ} (hu : u ∈ Ico 0 D.W)
    (hv : v ∈ Ioc 0 D.H) :
    ∃ i, u ∈ Ico (D.x i) (D.x i + D.a i) ∧ v ∈ Ioc (D.y i) (D.y i + D.b i) := by
  have : (u, v) ∈ Ico 0 D.W ×ˢ Ioc 0 D.H := ⟨hu, hv⟩
  rw [← D.iUnion_Ico_prod_Ioc, mem_iUnion] at this
  exact this

/-! ### Tiles at the top edge -/

/-- In a finite tiling, some tile has its top side on the top edge of the rectangle. -/
theorem exists_y_add_b_eq_H [Finite ι] : ∃ i, D.y i + D.b i = D.H := by
  obtain ⟨i, -, hi⟩ := D.exists_mem_Ico_prod_Ioc ⟨le_rfl, D.W_pos⟩ ⟨D.H_pos, le_rfl⟩
  exact ⟨i, le_antisymm (D.y_add_b_le i) hi.2⟩

/-! ### Descent and the poles -/

/-- In a finite tiling, every segment above the bottom edge carries the top side of a tile. -/
theorem exists_topOf_eq_of_level_pos [Finite ι] {p : D.SmithVertex} (hp : 0 < D.level p) :
    ∃ j, D.topOf j = p := by
  obtain ⟨⟨_ | _, i⟩, rfl⟩ := D.segment_surjective p
  swap
  · exact ⟨i, (D.segment_true i).symm⟩
  rw [level_segment, sideHeight_false] at hp
  -- The tile just below the left end of the bottom side of `i` reaches up to it.
  obtain ⟨j, hxj, hyj⟩ := D.exists_mem_Ico_prod_Ioc (D.x_mem_Ico i)
    ⟨hp, (le_add_of_nonneg_right (D.b_pos i).le).trans (D.y_add_b_le i)⟩
  rcases hyj.2.lt_or_eq with hlt | heq
  · have hij := D.eq_of_mem_tile ⟨le_rfl, lt_add_of_pos_right _ (D.a_pos i)⟩ hxj
      ⟨le_rfl, lt_add_of_pos_right _ (D.b_pos i)⟩ ⟨hyj.1.le, hlt⟩
    subst hij
    exact absurd hyj.1 (lt_irrefl _)
  · refine ⟨j, (D.segment_true j).symm.trans <| D.segment_eq_of_sidesMeet
      (D.sidesMeet_iff.2 ⟨by rw [sideHeight_true, sideHeight_false, heq], ?_, hxj.2.le⟩)⟩
    exact hxj.1.trans (le_add_of_nonneg_right (D.a_pos i).le)

/-- If the closed `x`-ranges of the sides at height `h` cover `[0, W)`, then the segment of any side
at height `h` runs from the left to the right edge of the rectangle. -/
private theorem segmentSet_eq_Icc_prod_of_forall_mem_Icc [Finite ι] {h : ℝ}
    (hcov : ∀ u ∈ Ico 0 D.W, ∃ ρ : Bool × ι, D.sideHeight ρ = h ∧
      u ∈ Icc (D.x ρ.2) (D.x ρ.2 + D.a ρ.2))
    {σ : Bool × ι} (hσ : D.sideHeight σ = h) :
    D.segmentSet (D.segment σ) = Icc 0 D.W ×ˢ {h} := by
  subst hσ
  refine Subset.antisymm (fun z hz => ?_) ?_
  · refine ⟨?_, by simpa using D.snd_eq_level_of_mem_segmentSet hz⟩
    obtain ⟨τ, -, hτ⟩ := D.mem_segmentSet.1 hz
    exact Icc_subset_Icc (D.x_nonneg τ.2) (D.x_add_a_le τ.2) (D.mem_side.1 hτ).1
  -- The connected set `[0, W) × {h}` is covered by sides and meets this segment, so it lies in it.
  have hsub : Ico 0 D.W ×ˢ {D.sideHeight σ} ⊆ D.segmentSet (D.segment σ) :=
    D.isComponentFamily_segmentSet.subset_of_isPreconnected
      (isPreconnected_Ico.prod isPreconnected_singleton)
      (fun z hz => by
        obtain ⟨ρ, hρ, hzρ⟩ := hcov z.1 hz.1
        exact mem_iUnion_of_mem ρ (D.mem_side.2 ⟨hzρ, hz.2.trans hρ.symm⟩))
      (mk_mem_prod (D.x_mem_Ico σ.2) (mem_singleton _))
      (D.side_subset_segmentSet σ (D.left_mem_side σ))
  have hclosure := closure_minimal hsub (D.isCompact_segmentSet _).isClosed
  rwa [closure_prod_eq, closure_Ico D.W_pos.ne, closure_singleton] at hclosure

/-- The segment at the top edge of a finite tiling is the whole top edge of the rectangle. -/
theorem segmentSet_topOf_of_y_add_b_eq_H [Finite ι] {i₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) :
    D.segmentSet (D.topOf i₀) = Icc 0 D.W ×ˢ {D.H} := by
  rw [← segment_true]
  refine D.segmentSet_eq_Icc_prod_of_forall_mem_Icc (fun u hu => ?_) (by rw [sideHeight_true, hi₀])
  obtain ⟨j, huj, hj⟩ := D.exists_mem_Ico_prod_Ioc hu ⟨D.H_pos, le_rfl⟩
  exact ⟨(true, j), by simpa using le_antisymm (D.y_add_b_le j) hj.2, Ico_subset_Icc_self huj⟩

/-- The segment at the bottom edge of a finite tiling is the whole bottom edge of the rectangle. -/
theorem segmentSet_bottomOf_of_y_eq_zero [Finite ι] {j₀ : ι} (hj₀ : D.y j₀ = 0) :
    D.segmentSet (D.bottomOf j₀) = Icc 0 D.W ×ˢ {0} := by
  rw [← segment_false]
  refine D.segmentSet_eq_Icc_prod_of_forall_mem_Icc (fun u hu => ?_) (by rw [sideHeight_false, hj₀])
  obtain ⟨j, huj, hj⟩ := D.exists_mem_tile hu ⟨le_rfl, D.H_pos⟩
  exact ⟨(false, j), by simpa using le_antisymm hj.1 (D.y_nonneg j), Ico_subset_Icc_self huj⟩

/-- A segment at the same level as a segment that runs from the left to the right edge of the
rectangle is that segment. -/
private theorem eq_of_segmentSet_eq_Icc_prod [Finite ι] {p q : D.SmithVertex}
    (hq : D.segmentSet q = Icc 0 D.W ×ˢ {D.level p}) : p = q := by
  obtain ⟨σ, rfl⟩ := D.segment_surjective p
  refine D.isComponentFamily_segmentSet.eq_of_mem
    (D.side_subset_segmentSet σ (D.left_mem_side σ)) ?_
  rw [hq, level_segment]
  exact mk_mem_prod (Ico_subset_Icc_self (D.x_mem_Ico σ.2)) (mem_singleton _)

/-- In a finite tiling, the only segment at the level of the top edge is the top segment of
any tile touching the top edge. -/
theorem level_eq_H_iff [Finite ι] {i₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H)
    {p : D.SmithVertex} : D.level p = D.H ↔ p = D.topOf i₀ := by
  refine ⟨fun hp => D.eq_of_segmentSet_eq_Icc_prod ?_, fun hp => hp ▸ (D.level_topOf i₀).trans hi₀⟩
  rw [hp, D.segmentSet_topOf_of_y_add_b_eq_H hi₀]

/-- In a finite tiling, the only segment at the level of the bottom edge is the bottom segment
of any tile touching the bottom edge. -/
theorem level_eq_zero_iff [Finite ι] {j₀ : ι} (hj₀ : D.y j₀ = 0)
    {p : D.SmithVertex} : D.level p = 0 ↔ p = D.bottomOf j₀ := by
  refine ⟨fun hp => D.eq_of_segmentSet_eq_Icc_prod ?_,
    fun hp => hp ▸ (D.level_bottomOf j₀).trans hj₀⟩
  rw [hp, D.segmentSet_bottomOf_of_y_eq_zero hj₀]

/-- **The poles of a finite tiling.** Every segment lies at a level in `[0, H]`, the only
segment at level `H` is the top segment of a tile touching the top edge, and the only segment at
level `0` is the bottom segment of a tile touching the bottom edge. -/
theorem level_poles [Finite ι] {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H) (hj₀ : D.y j₀ = 0)
    (p : D.SmithVertex) :
    D.level p ∈ Icc 0 D.H ∧ (D.level p = D.H → p = D.topOf i₀) ∧
      (D.level p = 0 → p = D.bottomOf j₀) :=
  ⟨⟨D.level_nonneg p, D.level_le_H p⟩, (D.level_eq_H_iff hi₀).1, (D.level_eq_zero_iff hj₀).1⟩

end RectTiling

end TauCeti
