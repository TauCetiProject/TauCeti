/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Rectangle.Basic
import TauCeti.Order.Interval.Set.RealGrid

/-!
# Grid tilings and their segments

`TauCeti.RectTiling.grid` cuts the rectangle `[0, k u) × [0, m v)` into `k` columns and `m` rows
of congruent tiles of width `u` and height `v`. The tile in column `r` and row `s` is
`[r u, r u + u) × [s v, s v + v)`, with rows counted from the bottom.

The grid has exactly `m + 1` horizontal segments, one on each of the lines `y = s v` for
`0 ≤ s ≤ m`. The equivalence `TauCeti.RectTiling.gridSegment` numbers them from the bottom, and
`TauCeti.RectTiling.topOf_grid` and `TauCeti.RectTiling.bottomOf_grid` locate the sides of
each tile. Neighbouring tiles of a row have sides that share only an endpoint, so the sides on one
line form a single segment because contact at one point counts as a meeting.
-/

public section

noncomputable section

open Function Set

namespace TauCeti

namespace RectTiling

variable (k m : ℕ) [NeZero k] [NeZero m] {u v : ℝ} (hu : 0 < u) (hv : 0 < v)

/-- The tiling of `[0, k u) × [0, m v)` by `k` columns and `m` rows of rectangles of width `u` and
height `v`. Tile `(r, s)` is `[r u, r u + u) × [s v, s v + v)`. -/
def grid : RectTiling (Fin k × Fin m) where
  W := k * u
  H := m * v
  x i := i.1 * u
  y i := i.2 * v
  a _ := u
  b _ := v
  W_pos := mul_pos (Nat.cast_pos.2 (NeZero.pos k)) hu
  H_pos := mul_pos (Nat.cast_pos.2 (NeZero.pos m)) hv
  a_pos _ := hu
  b_pos _ := hv
  pairwise_disjoint := by
    have hcells (w : ℝ) (n : ℕ) :
        Pairwise (Disjoint on fun r : Fin n => Ico (r * w) (r * w + w)) := fun r s hrs => by
      simpa [onFun, Real.gridCell_eq_Ico, add_one_mul] using
        Real.pairwise_disjoint_gridCell w (Nat.cast_injective.ne (Fin.val_injective.ne hrs))
    exact fun p q hpq => disjoint_prod.2 <|
      (not_and_or.1 (Prod.ext_iff.not.1 hpq)).imp (fun h => hcells u k h) fun h => hcells v m h
  iUnion_eq := by
    rw [iUnion_prod (fun r : Fin k => Ico (r * u) (r * u + u))
      fun s : Fin m => Ico (s * v) (s * v + v), Real.iUnion_Ico_natCast_mul,
      Real.iUnion_Ico_natCast_mul]

/-- A grid is as wide as its columns together. -/
@[simp] theorem grid_W : (grid k m hu hv).W = k * u := (rfl)

/-- A grid is as high as its rows together. -/
@[simp] theorem grid_H : (grid k m hu hv).H = m * v := (rfl)

/-- The left coordinate of a grid tile is determined by its column. -/
@[simp] theorem grid_x (i : Fin k × Fin m) : (grid k m hu hv).x i = i.1 * u := (rfl)

/-- The bottom coordinate of a grid tile is determined by its row. -/
@[simp] theorem grid_y (i : Fin k × Fin m) : (grid k m hu hv).y i = i.2 * v := (rfl)

/-- All tiles of a grid have the same width. -/
@[simp] theorem grid_a (i : Fin k × Fin m) : (grid k m hu hv).a i = u := (rfl)

/-- All tiles of a grid have the same height. -/
@[simp] theorem grid_b (i : Fin k × Fin m) : (grid k m hu hv).b i = v := (rfl)

/-! ### The segments -/

/-- The top sides of a row of a grid lie on one segment, and so do the bottom sides. -/
private theorem segment_grid_eq (β : Bool) (r : Fin k) (s : Fin m) :
    (grid k m hu hv).segment (β, r, s) = (grid k m hu hv).segment (β, 0, s) := by
  obtain ⟨n, hn⟩ := r
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih (Nat.lt_of_succ_lt hn)]
    refine segment_eq_of_sidesMeet _ ((sidesMeet_iff _).2 ⟨by simp [sideHeight_def], ?_, ?_⟩) <;>
      simp only [grid_x, grid_a, Nat.cast_add, Nat.cast_one] <;> linarith

/-- The segment on the line `y = s v`: the bottom edge for `s = 0`, and otherwise the segment on
top of row `s - 1`. -/
private def gridSegmentFun (s : Fin (m + 1)) : (grid k m hu hv).SmithVertex :=
  Fin.cases ((grid k m hu hv).bottomOf 0) (fun t => (grid k m hu hv).topOf (0, t)) s

private theorem topOf_eq_gridSegmentFun (i : Fin k × Fin m) :
    (grid k m hu hv).topOf i = gridSegmentFun k m hu hv i.2.succ := by
  rw [← segment_true, segment_grid_eq, segment_true, gridSegmentFun, Fin.cases_succ]

private theorem bottomOf_eq_gridSegmentFun (i : Fin k × Fin m) :
    (grid k m hu hv).bottomOf i = gridSegmentFun k m hu hv i.2.castSucc := by
  obtain ⟨r, s⟩ := i
  rw [← segment_false, segment_grid_eq, segment_false]
  rcases eq_or_ne s 0 with rfl | hs
  · simp [gridSegmentFun, ← Prod.zero_eq_mk]
  -- The tile below `(0, s)` has its top side on the bottom side of `(0, s)`.
  obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 (Fin.castSucc_ne_zero_iff.2 hs)
  have hst : (s : ℝ) = t + 1 := by exact_mod_cast (congrArg Fin.val ht).symm
  rw [← ht, gridSegmentFun, Fin.cases_succ, ← segment_false, ← segment_true]
  exact segment_eq_of_sidesMeet _ ((sidesMeet_iff _).2 (by simp [hst, add_one_mul, hu.le]))

private theorem level_gridSegmentFun (s : Fin (m + 1)) :
    (grid k m hu hv).level (gridSegmentFun k m hu hv s) = s * v := by
  cases s using Fin.cases with
  | zero => simp [gridSegmentFun]
  | succ t => simp [gridSegmentFun, add_one_mul]

/-- The segments of a grid with `m` rows, numbered from the bottom by `0, …, m`. Segment `s` lies
on the line `y = s v` and spans the whole width of the rectangle. -/
def gridSegment : Fin (m + 1) ≃ (grid k m hu hv).SmithVertex :=
  Equiv.ofBijective (gridSegmentFun k m hu hv) <| by
    refine ⟨fun s t hst => ?_, fun p => ?_⟩
    · have := congrArg (grid k m hu hv).level hst
      rw [level_gridSegmentFun, level_gridSegmentFun, mul_left_inj' hv.ne'] at this
      exact Fin.ext (by exact_mod_cast this)
    · obtain ⟨⟨_ | _, i⟩, rfl⟩ := (grid k m hu hv).segment_surjective p
      · exact ⟨_, by rw [segment_false, bottomOf_eq_gridSegmentFun]⟩
      · exact ⟨_, by rw [segment_true, topOf_eq_gridSegmentFun]⟩

/-- The top side of a tile in row `s` lies on segment `s + 1`. -/
@[simp] theorem topOf_grid (i : Fin k × Fin m) :
    (grid k m hu hv).topOf i = gridSegment k m hu hv i.2.succ :=
  topOf_eq_gridSegmentFun k m hu hv i

/-- The bottom side of a tile in row `s` lies on segment `s`. -/
@[simp] theorem bottomOf_grid (i : Fin k × Fin m) :
    (grid k m hu hv).bottomOf i = gridSegment k m hu hv i.2.castSucc :=
  bottomOf_eq_gridSegmentFun k m hu hv i

/-- Segment `s` of a grid lies at level `s v`. -/
@[simp] theorem level_gridSegment (s : Fin (m + 1)) :
    (grid k m hu hv).level (gridSegment k m hu hv s) = s * v :=
  level_gridSegmentFun k m hu hv s

/-- A grid with `m` rows has `m + 1` segments. -/
@[simp] theorem card_smithVertex_grid : Fintype.card (grid k m hu hv).SmithVertex = m + 1 := by
  rw [← Fintype.card_congr (gridSegment k m hu hv), Fintype.card_fin]

end RectTiling

end TauCeti
