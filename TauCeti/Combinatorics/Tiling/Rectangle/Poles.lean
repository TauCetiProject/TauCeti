/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Combinatorics.Tiling.Rectangle.Basic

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

Both edge statements reduce to the connectedness of `[0, W)`. Finitely many closed `x`-ranges
of sides at the same height that cover `[0, W)` cannot split into two classes with disjoint
unions.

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

/-- Sides at height `h` whose closed `x`-ranges cover `[0, W)` all lie on one segment. -/
private theorem segment_eq_of_forall_mem_Icc [Finite ι] {h : ℝ}
    (hcov : ∀ u ∈ Ico 0 D.W, ∃ ρ : Bool × ι, D.sideHeight ρ = h ∧
      u ∈ Icc (D.x ρ.2) (D.x ρ.2 + D.a ρ.2))
    {σ τ : Bool × ι} (hσ : D.sideHeight σ = h) (hτ : D.sideHeight τ = h) :
    D.segment σ = D.segment τ := by
  by_contra hne
  -- Split the ranges into those on the segment of `σ` and the others.
  let S : Set (Bool × ι) := {ρ | D.sideHeight ρ = h ∧ D.segment ρ = D.segment σ}
  let T : Set (Bool × ι) := {ρ | D.sideHeight ρ = h ∧ D.segment ρ ≠ D.segment σ}
  have hclosed (R : Set (Bool × ι)) :
      IsClosed (⋃ ρ ∈ R, Icc (D.x ρ.2) (D.x ρ.2 + D.a ρ.2)) :=
    R.toFinite.isClosed_biUnion fun _ _ => isClosed_Icc
  have hmem {ρ : Bool × ι} {R : Set (Bool × ι)} (hρ : ρ ∈ R) :
      D.x ρ.2 ∈ Ico 0 D.W ∩ ⋃ ρ ∈ R, Icc (D.x ρ.2) (D.x ρ.2 + D.a ρ.2) :=
    ⟨D.x_mem_Ico ρ.2, mem_biUnion hρ ⟨le_rfl, le_add_of_nonneg_right (D.a_pos ρ.2).le⟩⟩
  have hST : Ico 0 D.W ⊆ (⋃ ρ ∈ S, Icc (D.x ρ.2) (D.x ρ.2 + D.a ρ.2)) ∪
      ⋃ ρ ∈ T, Icc (D.x ρ.2) (D.x ρ.2 + D.a ρ.2) := by
    intro u hu
    obtain ⟨ρ, hρ, huρ⟩ := hcov u hu
    by_cases hρσ : D.segment ρ = D.segment σ
    · exact Or.inl (mem_biUnion (x := ρ) ⟨hρ, hρσ⟩ huρ)
    · exact Or.inr (mem_biUnion (x := ρ) ⟨hρ, hρσ⟩ huρ)
  -- By connectedness of `[0, W)`, some point lies in ranges of both kinds, which then meet.
  obtain ⟨u, -, hS, hT⟩ := isPreconnected_closed_iff.1 isPreconnected_Ico _ _ (hclosed S)
    (hclosed T) hST ⟨_, hmem (R := S) ⟨hσ, rfl⟩⟩ ⟨_, hmem (R := T) ⟨hτ, Ne.symm hne⟩⟩
  obtain ⟨ρ, ⟨hρ, hρσ⟩, huρ⟩ := mem_iUnion₂.1 hS
  obtain ⟨ρ', ⟨hρ', hρ'σ⟩, huρ'⟩ := mem_iUnion₂.1 hT
  exact hρ'σ (hρσ ▸ (D.segment_eq_of_sidesMeet (D.sidesMeet_iff.2
    ⟨hρ.trans hρ'.symm, huρ.1.trans huρ'.2, huρ'.1.trans huρ.2⟩)).symm)

/-- In a finite tiling, the only segment at the level of the top edge is the top segment of
any tile touching the top edge. -/
theorem level_eq_H_iff [Finite ι] {i₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H)
    {p : D.SmithVertex} : D.level p = D.H ↔ p = D.topOf i₀ := by
  refine ⟨fun hp => ?_, fun hp => hp ▸ (D.level_topOf i₀).trans hi₀⟩
  obtain ⟨σ, rfl⟩ := D.segment_surjective p
  rw [level_segment] at hp
  rw [← segment_true]
  refine D.segment_eq_of_forall_mem_Icc (fun u hu => ?_) hp (by rw [sideHeight_true, hi₀])
  obtain ⟨j, huj, hj⟩ := D.exists_mem_Ico_prod_Ioc hu ⟨D.H_pos, le_rfl⟩
  exact ⟨(true, j), by simpa using le_antisymm (D.y_add_b_le j) hj.2, Ico_subset_Icc_self huj⟩

/-- In a finite tiling, the only segment at the level of the bottom edge is the bottom segment
of any tile touching the bottom edge. -/
theorem level_eq_zero_iff [Finite ι] {j₀ : ι} (hj₀ : D.y j₀ = 0)
    {p : D.SmithVertex} : D.level p = 0 ↔ p = D.bottomOf j₀ := by
  refine ⟨fun hp => ?_, fun hp => hp ▸ (D.level_bottomOf j₀).trans hj₀⟩
  obtain ⟨σ, rfl⟩ := D.segment_surjective p
  rw [level_segment] at hp
  rw [← segment_false]
  refine D.segment_eq_of_forall_mem_Icc (fun u hu => ?_) hp (by rw [sideHeight_false, hj₀])
  obtain ⟨j, huj, hj⟩ := D.exists_mem_tile hu ⟨le_rfl, D.H_pos⟩
  exact ⟨(false, j), by simpa using le_antisymm hj.1 (D.y_nonneg j), Ico_subset_Icc_self huj⟩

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
