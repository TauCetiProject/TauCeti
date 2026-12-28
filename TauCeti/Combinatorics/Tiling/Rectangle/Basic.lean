/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Data.Set.Lattice.Image

/-!
# Rectangle tilings and their horizontal segments

A `TauCeti.RectTiling` partitions a half-open rectangle into half-open rectangular tiles. The
tiles are an indexed family, and `TauCeti.RectTiling.reindex` changes the index type.
For horizontal sides we include both endpoints, so even a single common endpoint joins
two sides into the same segment. The segments `TauCeti.RectTiling.SmithVertex` are the
classes of sides linked by chains of such meetings.

By `TauCeti.RectTiling.existsUnique_apply_segment_eq`, any function on sides that agrees on meeting
sides descends uniquely to segments. For a finite tiling given by explicit coordinates,
`TauCeti.RectTiling.smithVertexEquiv` numbers the segments in this way, and
`TauCeti.RectTiling.smithVertexEquivOfSideHeight` does so by their heights if these differ and each
segment has a representative side that meets every side of the segment. Meeting sides have equal
heights, so each segment has a well-defined level. A tile's top and bottom segments are distinct
because their levels differ by the tile's positive height.

Every tile lies inside the rectangle (`TauCeti.RectTiling.tile_subset`), so every level lies
in `[0, H]`. Every point of the rectangle lies in exactly one tile
(`TauCeti.RectTiling.exists_mem_tile` and `TauCeti.RectTiling.eq_of_mem_tile`), and the tiles
stay disjoint when closed at the top instead of the bottom
(`TauCeti.RectTiling.pairwise_disjoint_Ico_prod_Ioc`).

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §1.1 and the remark on rectangulations
  on p. 315.
-/

public section

noncomputable section

namespace TauCeti

open Function in
/-- A partition of `[0, W) × [0, H)` into half-open rectangles of positive width and height,
indexed by `ι`. -/
@[ext]
structure RectTiling (ι : Type*) where
  /-- Width of the tiled rectangle. -/
  W : ℝ
  /-- Height of the tiled rectangle. -/
  H : ℝ
  /-- Left coordinate of each tile. -/
  x : ι → ℝ
  /-- Bottom coordinate of each tile. -/
  y : ι → ℝ
  /-- Width of each tile. -/
  a : ι → ℝ
  /-- Height of each tile. -/
  b : ι → ℝ
  /-- The tiled rectangle has positive width. -/
  W_pos : 0 < W
  /-- The tiled rectangle has positive height. -/
  H_pos : 0 < H
  /-- Each tile has positive width. -/
  a_pos : ∀ i, 0 < a i
  /-- Each tile has positive height. -/
  b_pos : ∀ i, 0 < b i
  /-- Distinct tiles are disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on fun i =>
    Set.Ico (x i) (x i + a i) ×ˢ Set.Ico (y i) (y i + b i))
  /-- The union of the tiles is exactly the given rectangle. -/
  iUnion_eq : ⋃ i, Set.Ico (x i) (x i + a i) ×ˢ Set.Ico (y i) (y i + b i) =
    Set.Ico 0 W ×ˢ Set.Ico 0 H

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι)

/-- The same tiling with its tiles indexed by `κ` through an equivalence `e : κ ≃ ι`. -/
def reindex {κ : Type*} (e : κ ≃ ι) : RectTiling κ where
  W := D.W
  H := D.H
  x := D.x ∘ e
  y := D.y ∘ e
  a := D.a ∘ e
  b := D.b ∘ e
  W_pos := D.W_pos
  H_pos := D.H_pos
  a_pos i := D.a_pos (e i)
  b_pos i := D.b_pos (e i)
  pairwise_disjoint := D.pairwise_disjoint.comp_of_injective e.injective
  iUnion_eq := (e.surjective.iUnion_comp fun i =>
    Set.Ico (D.x i) (D.x i + D.a i) ×ˢ Set.Ico (D.y i) (D.y i + D.b i)).trans D.iUnion_eq

section Reindex

variable {κ : Type*} (e : κ ≃ ι)

/-- Reindexing the tiles keeps the width of the rectangle. -/
@[simp] theorem reindex_W : (D.reindex e).W = D.W := (rfl)

/-- Reindexing the tiles keeps the height of the rectangle. -/
@[simp] theorem reindex_H : (D.reindex e).H = D.H := (rfl)

/-- The left coordinate of a tile after reindexing. -/
@[simp] theorem reindex_x (i : κ) : (D.reindex e).x i = D.x (e i) := (rfl)

/-- The bottom coordinate of a tile after reindexing. -/
@[simp] theorem reindex_y (i : κ) : (D.reindex e).y i = D.y (e i) := (rfl)

/-- The width of a tile after reindexing. -/
@[simp] theorem reindex_a (i : κ) : (D.reindex e).a i = D.a (e i) := (rfl)

/-- The height of a tile after reindexing. -/
@[simp] theorem reindex_b (i : κ) : (D.reindex e).b i = D.b (e i) := (rfl)

end Reindex

/-- The height of a horizontal side, with `true` for the top and `false` for the bottom. -/
def sideHeight (σ : Bool × ι) : ℝ := if σ.1 then D.y σ.2 + D.b σ.2 else D.y σ.2

/-- The side tag determines whether to add the tile height to the bottom coordinate. -/
theorem sideHeight_def (σ : Bool × ι) :
    D.sideHeight σ = if σ.1 then D.y σ.2 + D.b σ.2 else D.y σ.2 := (rfl)

/-- The top side is one tile height above the bottom. -/
@[simp] theorem sideHeight_true (i : ι) : D.sideHeight (true, i) = D.y i + D.b i := by
  simp [sideHeight_def]

/-- The bottom side is at the tile's bottom coordinate. -/
@[simp] theorem sideHeight_false (i : ι) : D.sideHeight (false, i) = D.y i := by
  simp [sideHeight_def]

/-- Horizontal sides meet if they have equal heights and their closed horizontal ranges
intersect, even at just one endpoint. -/
def SidesMeet (σ τ : Bool × ι) : Prop :=
  D.sideHeight σ = D.sideHeight τ ∧ D.x σ.2 ≤ D.x τ.2 + D.a τ.2 ∧ D.x τ.2 ≤ D.x σ.2 + D.a σ.2

/-- The height and endpoint tests for two sides to meet. -/
theorem sidesMeet_iff {σ τ : Bool × ι} :
    D.SidesMeet σ τ ↔ D.sideHeight σ = D.sideHeight τ ∧
      D.x σ.2 ≤ D.x τ.2 + D.a τ.2 ∧ D.x τ.2 ≤ D.x σ.2 + D.a σ.2 := Iff.rfl

/-- Horizontal sides modulo the equivalence generated by meeting. In a finite tiling
each class corresponds to one maximal horizontal segment. -/
def SmithVertex : Type _ := Quot D.SidesMeet

/-- The segment carrying a horizontal side. -/
def segment (σ : Bool × ι) : D.SmithVertex := Quot.mk _ σ

/-- Every segment carries a side of some tile. -/
theorem segment_surjective : Function.Surjective D.segment := Quot.mk_surjective

/-- Two sides give the same segment exactly when they are linked by a chain of meetings. -/
theorem segment_eq_segment_iff {σ τ : Bool × ι} :
    D.segment σ = D.segment τ ↔ Relation.EqvGen D.SidesMeet σ τ := Quot.eq

/-- Meeting horizontal sides lie on the same segment. -/
@[grind →] theorem segment_eq_of_sidesMeet {σ τ : Bool × ι} (h : D.SidesMeet σ τ) :
    D.segment σ = D.segment τ := Quot.sound h

/-- A function on horizontal sides that agrees on meeting sides descends uniquely to segments. -/
theorem existsUnique_apply_segment_eq {α : Sort*} (f : Bool × ι → α)
    (hf : ∀ σ τ, D.SidesMeet σ τ → f σ = f τ) :
    ∃! g : D.SmithVertex → α, ∀ σ, g (D.segment σ) = f σ :=
  ⟨Quot.lift f hf, Quot.lift_mk f hf, fun _ hg =>
    D.segment_surjective.injective_comp_right (funext hg)⟩

/-- The segment carrying the top of tile `i`. -/
def topOf (i : ι) : D.SmithVertex := D.segment (true, i)

/-- The segment carrying the bottom of tile `i`. -/
def bottomOf (i : ι) : D.SmithVertex := D.segment (false, i)

/-- The upper side represents the top segment. -/
@[simp] theorem segment_true (i : ι) : D.segment (true, i) = D.topOf i := (rfl)

/-- The lower side represents the bottom segment. -/
@[simp] theorem segment_false (i : ι) : D.segment (false, i) = D.bottomOf i := (rfl)

/-- The segments numbered by `κ`: the number `f σ` of a side `σ` agrees on sides that meet, and
every number `k` has a side `g k` that lies on the same segment as all sides with number `k`. For a
finite tiling given by explicit coordinates, this identifies the segments by checks on finitely many
sides. -/
def smithVertexEquiv {κ : Type*} (f : Bool × ι → κ) (g : κ → Bool × ι)
    (hf : ∀ σ τ, D.SidesMeet σ τ → f σ = f τ) (hg : ∀ σ, D.segment (g (f σ)) = D.segment σ)
    (hfg : Function.LeftInverse f g) : D.SmithVertex ≃ κ where
  toFun := Quot.lift f hf
  invFun k := D.segment (g k)
  left_inv p := by
    obtain ⟨σ, rfl⟩ := D.segment_surjective p
    exact hg σ
  right_inv := hfg

section SmithVertexEquiv

variable {κ : Type*} {f : Bool × ι → κ} {g : κ → Bool × ι}
  (hf : ∀ σ τ, D.SidesMeet σ τ → f σ = f τ) (hg : ∀ σ, D.segment (g (f σ)) = D.segment σ)
  (hfg : Function.LeftInverse f g)

/-- A segment has the number of any side representing it. -/
@[simp] theorem smithVertexEquiv_segment (σ : Bool × ι) :
    D.smithVertexEquiv f g hf hg hfg (D.segment σ) = f σ := (rfl)

/-- The number of the segment above a tile. -/
@[simp] theorem smithVertexEquiv_topOf (i : ι) :
    D.smithVertexEquiv f g hf hg hfg (D.topOf i) = f (true, i) := (rfl)

/-- The number of the segment below a tile. -/
@[simp] theorem smithVertexEquiv_bottomOf (i : ι) :
    D.smithVertexEquiv f g hf hg hfg (D.bottomOf i) = f (false, i) := (rfl)

/-- The segment with number `k` carries the side `g k`. -/
@[simp] theorem smithVertexEquiv_symm_apply (k : κ) :
    (D.smithVertexEquiv f g hf hg hfg).symm k = D.segment (g k) := (rfl)

end SmithVertexEquiv

/-- The common height of the sides in a segment. -/
def level : D.SmithVertex → ℝ := Quot.lift D.sideHeight fun _ _ h => h.1

/-- A segment has the height of any side representing it. -/
@[simp] theorem level_segment (σ : Bool × ι) : D.level (D.segment σ) = D.sideHeight σ :=
  Quot.lift_mk D.sideHeight (fun _ _ h => (D.sidesMeet_iff.mp h).1) σ

/-- The level of the segment above a tile. -/
@[simp] theorem level_topOf (i : ι) : D.level (D.topOf i) = D.y i + D.b i := by
  rw [← segment_true, level_segment, sideHeight_true]

/-- The level of the segment below a tile. -/
@[simp] theorem level_bottomOf (i : ι) : D.level (D.bottomOf i) = D.y i := by
  rw [← segment_false, level_segment, sideHeight_false]

/-- Tiles between the same two segments have the same height, the difference of the levels. -/
theorem b_eq_of_topOf_eq_of_bottomOf_eq {i j : ι} (ht : D.topOf i = D.topOf j)
    (hb : D.bottomOf i = D.bottomOf j) : D.b i = D.b j := by
  have ht' := congrArg D.level ht
  have hb' := congrArg D.level hb
  rw [level_topOf, level_topOf] at ht'
  rw [level_bottomOf, level_bottomOf] at hb'
  rwa [hb', add_right_inj] at ht'

/-- **No parallel tiles.** In a perfect squared rectangle, a tiling by squares of pairwise distinct
sides, a tile is determined by the segments above and below it. -/
theorem eq_of_topOf_eq_of_bottomOf_eq (hD : ∀ i, D.a i = D.b i) (hinj : Function.Injective D.a)
    {i j : ι} (ht : D.topOf i = D.topOf j) (hb : D.bottomOf i = D.bottomOf j) : i = j :=
  hinj <| by rw [hD, hD, D.b_eq_of_topOf_eq_of_bottomOf_eq ht hb]

/-! ### Numbering the segments by their heights -/

section SideHeight

variable {κ : Type*} {f : Bool × ι → κ} {g : κ → Bool × ι} {h : κ → ℝ}

/-- If the sides with number `k` have height `h k`, then so does the segment with number `k`. -/
theorem level_eq_apply_smithVertexEquiv (hh : ∀ σ, D.sideHeight σ = h (f σ))
    (hf : ∀ σ τ, D.SidesMeet σ τ → f σ = f τ) (hg : ∀ σ, D.segment (g (f σ)) = D.segment σ)
    (hfg : Function.LeftInverse f g) (p : D.SmithVertex) :
    D.level p = h (D.smithVertexEquiv f g hf hg hfg p) := by
  obtain ⟨σ, rfl⟩ := D.segment_surjective p
  rw [level_segment, smithVertexEquiv_segment, hh]

/-- The segments numbered by `κ` when they lie at pairwise distinct heights `h k`: the sides with
number `k` have height `h k`, and all of them meet the side `g k`. -/
abbrev smithVertexEquivOfSideHeight (f : Bool × ι → κ) (g : κ → Bool × ι) (h : κ → ℝ)
    (hh : ∀ σ, D.sideHeight σ = h (f σ)) (hinj : Function.Injective h)
    (hg : ∀ σ, D.SidesMeet (g (f σ)) σ) (hfg : Function.LeftInverse f g) : D.SmithVertex ≃ κ :=
  D.smithVertexEquiv f g
    (fun σ τ hστ => hinj <| by rw [← hh, ← hh, (D.sidesMeet_iff.1 hστ).1])
    (fun σ => D.segment_eq_of_sidesMeet (hg σ)) hfg

end SideHeight

/-! ### Tiles lie in the rectangle -/

section TileBounds

open Function Set

/-- Each tile lies inside the tiled rectangle. -/
theorem tile_subset (i : ι) :
    Ico (D.x i) (D.x i + D.a i) ×ˢ Ico (D.y i) (D.y i + D.b i) ⊆ Ico 0 D.W ×ˢ Ico 0 D.H :=
  D.iUnion_eq ▸
    subset_iUnion (fun j => Ico (D.x j) (D.x j + D.a j) ×ˢ Ico (D.y j) (D.y j + D.b j)) i

private theorem Ico_subset_Ico_and (i : ι) :
    Ico (D.x i) (D.x i + D.a i) ⊆ Ico 0 D.W ∧ Ico (D.y i) (D.y i + D.b i) ⊆ Ico 0 D.H := by
  have h := D.tile_subset i
  rw [prod_subset_prod_iff] at h
  simpa [D.a_pos i, D.b_pos i] using h

/-- The left side of each tile lies right of the left edge of the rectangle. -/
theorem x_nonneg (i : ι) : 0 ≤ D.x i :=
  ((Ico_subset_Ico_iff (lt_add_of_pos_right _ (D.a_pos i))).1 (D.Ico_subset_Ico_and i).1).1

/-- The right side of each tile lies left of the right edge of the rectangle. -/
theorem x_add_a_le (i : ι) : D.x i + D.a i ≤ D.W :=
  ((Ico_subset_Ico_iff (lt_add_of_pos_right _ (D.a_pos i))).1 (D.Ico_subset_Ico_and i).1).2

/-- The bottom side of each tile lies above the bottom edge of the rectangle. -/
theorem y_nonneg (i : ι) : 0 ≤ D.y i :=
  ((Ico_subset_Ico_iff (lt_add_of_pos_right _ (D.b_pos i))).1 (D.Ico_subset_Ico_and i).2).1

/-- The top side of each tile lies below the top edge of the rectangle. -/
theorem y_add_b_le (i : ι) : D.y i + D.b i ≤ D.H :=
  ((Ico_subset_Ico_iff (lt_add_of_pos_right _ (D.b_pos i))).1 (D.Ico_subset_Ico_and i).2).2

/-- The left end of each tile lies in the horizontal range `[0, W)` of the rectangle. -/
theorem x_mem_Ico (i : ι) : D.x i ∈ Ico 0 D.W :=
  ⟨D.x_nonneg i, (lt_add_of_pos_right _ (D.a_pos i)).trans_le (D.x_add_a_le i)⟩

/-- Every segment lies at a nonnegative level. -/
theorem level_nonneg (p : D.SmithVertex) : 0 ≤ D.level p := by
  obtain ⟨⟨_ | _, i⟩, rfl⟩ := D.segment_surjective p
  · simpa using D.y_nonneg i
  · simpa using add_nonneg (D.y_nonneg i) (D.b_pos i).le

/-- Every segment lies at a level at most the height of the rectangle. -/
theorem level_le_H (p : D.SmithVertex) : D.level p ≤ D.H := by
  obtain ⟨⟨_ | _, i⟩, rfl⟩ := D.segment_surjective p
  · simpa using (le_add_of_nonneg_right (D.b_pos i).le).trans (D.y_add_b_le i)
  · simpa using D.y_add_b_le i

/-- Every point of the rectangle lies in some tile. -/
theorem exists_mem_tile {u v : ℝ} (hu : u ∈ Ico 0 D.W) (hv : v ∈ Ico 0 D.H) :
    ∃ i, u ∈ Ico (D.x i) (D.x i + D.a i) ∧ v ∈ Ico (D.y i) (D.y i + D.b i) := by
  have : (u, v) ∈ Ico 0 D.W ×ˢ Ico 0 D.H := ⟨hu, hv⟩
  rw [← D.iUnion_eq, mem_iUnion] at this
  exact this

/-- Two tiles containing a common point are the same tile. -/
theorem eq_of_mem_tile {i j : ι} {u v : ℝ} (hi : u ∈ Ico (D.x i) (D.x i + D.a i))
    (hj : u ∈ Ico (D.x j) (D.x j + D.a j)) (hvi : v ∈ Ico (D.y i) (D.y i + D.b i))
    (hvj : v ∈ Ico (D.y j) (D.y j + D.b j)) : i = j := by
  by_contra hij
  exact (D.pairwise_disjoint hij).notMem_of_mem_left (a := (u, v)) ⟨hi, hvi⟩ ⟨hj, hvj⟩

/-- Distinct tiles closed at the top instead of the bottom are disjoint. -/
theorem pairwise_disjoint_Ico_prod_Ioc : Pairwise (Disjoint on fun i =>
    Ico (D.x i) (D.x i + D.a i) ×ˢ Ioc (D.y i) (D.y i + D.b i)) := by
  intro i j hij
  rw [Function.onFun, disjoint_left]
  rintro ⟨u, v⟩ ⟨hui, hvi⟩ ⟨huj, hvj⟩
  -- A point slightly below `v` lies in both tiles.
  refine hij (D.eq_of_mem_tile hui huj (v := max (D.y i) (D.y j)) ⟨le_max_left _ _, ?_⟩
    ⟨le_max_right _ _, ?_⟩)
  · exact (max_lt hvi.1 hvj.1).trans_le hvi.2
  · exact (max_lt hvi.1 hvj.1).trans_le hvj.2

/-- Some tile has its bottom side on the bottom edge of the rectangle. -/
theorem exists_y_eq_zero : ∃ j, D.y j = 0 := by
  obtain ⟨j, -, hj⟩ := D.exists_mem_tile ⟨le_rfl, D.W_pos⟩ ⟨le_rfl, D.H_pos⟩
  exact ⟨j, le_antisymm hj.1 (D.y_nonneg j)⟩

end TileBounds

/-- No tile joins a segment to itself. -/
@[simp] theorem topOf_ne_bottomOf (i : ι) : D.topOf i ≠ D.bottomOf i := by
  apply ne_of_apply_ne D.level
  rw [← sub_ne_zero, level_topOf, level_bottomOf, add_sub_cancel_left]
  exact (D.b_pos i).ne'

/-- A tile's bottom segment is distinct from its top segment. -/
@[simp] theorem bottomOf_ne_topOf (i : ι) : D.bottomOf i ≠ D.topOf i :=
  (D.topOf_ne_bottomOf i).symm

/-- A finite tiling has finitely many segments. -/
instance [Finite ι] : Finite D.SmithVertex := Quot.finite _

/-- The segments of a finite tiling as a finite type. -/
instance [Finite ι] : Fintype D.SmithVertex := Fintype.ofFinite _

/-- Classical equality testing for segments. -/
instance : DecidableEq D.SmithVertex := Classical.decEq _

/-- The aspect ratio of a tile, used as the conductance of its wire. -/
def aspectRatio (i : ι) : ℝ := D.a i / D.b i

/-- The aspect ratio is width divided by height. -/
@[simp] theorem aspectRatio_apply (i : ι) : D.aspectRatio i = D.a i / D.b i := (rfl)

/-- Each tile has positive aspect ratio. -/
theorem aspectRatio_pos (i : ι) : 0 < D.aspectRatio i := by
  rw [aspectRatio_apply]
  exact div_pos (D.a_pos i) (D.b_pos i)

end RectTiling

end TauCeti
