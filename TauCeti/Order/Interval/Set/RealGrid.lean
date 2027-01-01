/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.ToIntervalMod
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Order.SuccPred.IntervalSucc

/-!
# Uniform interval grids on the real line

For a positive width `ε`, the half-open intervals
`[k * ε, (k + 1) * ε)`, indexed by integers, partition the real line.
A point belongs to the cell indexed by `⌊s / ε⌋`, and the distance
from a point to the cell's left endpoint is bounded by the width.

Pairwise disjointness follows from Mathlib's `Set.pairwise_disjoint_Ico_zsmul`.
Coverage follows from Mathlib's `iUnion_Ico_zsmul`.
The named grid-cell results provide a partition API for constructions that
operate on this family. Finite grids are available too: the `k` intervals `[r * u, r * u + u)`,
`r < k`, have union `[0, k * u)` (`Real.iUnion_Ico_natCast_mul`), and a bounded interval `[a, b]`
can be
subdivided into `N` equal pieces of width below any positive bound
(`Real.exists_nat_step_lt_of_lt`), giving a strictly increasing subdivision of mesh below that bound
(`Real.exists_strictMono_subdivision_mesh_lt`). For any length `ℓ` with `0 < ℓ ≤ b - a`, the
common length of the pieces can also be kept between `ℓ / 2` and `ℓ`
(`Real.exists_nat_div_le_and_le_two_mul`), so that a rectangle with sides of positive length has
arbitrarily fine grids in whose cells neither side is longer than twice the other
(`Real.exists_balanced_grid`). The theorem `Real.exists_interval_grid_point`
locates a grid point just to the left of any point of a bounded interval. Borel measurability is
developed in
`TauCeti.MeasureTheory.Constructions.BorelSpace.Real`.

Adapted from the Kitware DKPS formalization,
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/SpectralGrid.lean`.
-/

public section

open Set

namespace Real

/-- The half-open interval between successive integer multiples of `ε`. -/
def gridCell (ε : ℝ) (k : ℤ) : Set ℝ :=
  Ico (k • ε) ((k + 1) • ε)

/-- The multiplicative form of the endpoints of a grid cell. -/
theorem gridCell_eq_Ico (ε : ℝ) (k : ℤ) :
    gridCell ε k = Ico ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) := by
  simp only [gridCell, zsmul_eq_mul, Int.cast_add, Int.cast_one]

/-- Membership in a grid cell is given by its two endpoint inequalities. -/
@[simp] theorem mem_gridCell {ε : ℝ} {k : ℤ} {s : ℝ} :
    s ∈ gridCell ε k ↔ (k : ℝ) * ε ≤ s ∧ s < ((k : ℝ) + 1) * ε := by
  rw [gridCell_eq_Ico]
  exact Iff.rfl

/-- Distinct grid cells are disjoint, including when their width is nonpositive. -/
theorem pairwise_disjoint_gridCell (ε : ℝ) :
    Pairwise (Function.onFun Disjoint (gridCell ε)) := by
  intro k l hkl
  -- The intervals are literally the integer-smul cells of Mathlib.
  change Disjoint (Ico (k • ε) ((k + 1) • ε))
    (Ico (l • ε) ((l + 1) • ε))
  exact (Set.pairwise_disjoint_Ico_zsmul ε) hkl

/-- For positive width, the index of the grid cell containing `s` is `⌊s / ε⌋`. -/
theorem mem_gridCell_iff_floor {ε : ℝ} (hε : 0 < ε) (k : ℤ) (s : ℝ) :
    s ∈ gridCell ε k ↔ ⌊s / ε⌋ = k := by
  rw [mem_gridCell, Int.floor_eq_iff]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨(le_div_iff₀ hε).2 hl, (div_lt_iff₀ hε).2 hu⟩
  · rintro ⟨hl, hu⟩
    exact ⟨(le_div_iff₀ hε).1 hl, (div_lt_iff₀ hε).1 hu⟩

/-- Every point belongs to the grid cell indexed by the floor of its scaled value. -/
theorem mem_gridCell_floor {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    s ∈ gridCell ε ⌊s / ε⌋ := by
  rw [mem_gridCell_iff_floor hε]

/-- Positive-width grid cells cover the entire real line.
This is Mathlib's integer-translate covering identity for the corresponding half-open intervals. -/
theorem iUnion_gridCell {ε : ℝ} (hε : 0 < ε) :
    (⋃ k : ℤ, gridCell ε k) = univ := by
  simpa only [gridCell] using (iUnion_Ico_zsmul hε)

/-- For every real `u`, the union of the `k` intervals `[r * u, r * u + u)`, `r < k`, is
`[0, k * u)`. For `u ≤ 0` all of these intervals are empty. -/
theorem iUnion_Ico_natCast_mul (u : ℝ) (k : ℕ) :
    ⋃ r : Fin k, Ico (r * u) (r * u + u) = Ico 0 (k * u) := by
  rcases le_total u 0 with hu | hu
  · rw [Ico_eq_empty_of_le (mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg hu)]
    simp [hu.not_gt]
  · rw [← zero_mul u, ← Nat.cast_zero, ← (Nat.mono_cast.mul_const hu).biUnion_Ico_Ico_map_succ 0 k]
    ext s
    simp [Fin.exists_iff, add_one_mul, and_left_comm]

/-- A cell containing a point must have strictly positive width. -/
theorem pos_of_mem_gridCell {ε : ℝ} {k : ℤ} {s : ℝ}
    (hs : s ∈ gridCell ε k) : 0 < ε := by
  obtain ⟨hl, hu⟩ := mem_gridCell.mp hs
  linarith

/-- Membership in a cell bounds the distance to its left endpoint by its width. -/
theorem abs_sub_le_of_mem_gridCell {ε : ℝ} {k : ℤ} {s : ℝ}
    (hs : s ∈ gridCell ε k) :
    |s - (k : ℝ) * ε| ≤ ε := by
  have hε : 0 < ε := pos_of_mem_gridCell hs
  obtain ⟨hl, hu⟩ := mem_gridCell.mp hs
  rw [abs_le]
  constructor <;> nlinarith [hε]

/-- Membership in a cell controls the absolute value of its points. -/
theorem abs_le_of_mem_gridCell {ε : ℝ} {k : ℤ} {s : ℝ}
    (hs : s ∈ gridCell ε k) :
    |s| ≤ (|(k : ℝ)| + 1) * ε := by
  have hε : 0 ≤ ε := (pos_of_mem_gridCell hs).le
  have hdist : |s - (k : ℝ) * ε| ≤ ε := abs_sub_le_of_mem_gridCell hs
  calc
    |s| = |(s - (k : ℝ) * ε) + (k : ℝ) * ε| := by rw [sub_add_cancel]
    _ ≤ |s - (k : ℝ) * ε| + |(k : ℝ) * ε| := abs_add_le _ _
    _ ≤ ε + |(k : ℝ)| * ε := by
      rw [abs_mul, abs_of_nonneg hε]
      exact add_le_add hdist (le_refl (|(k : ℝ)| * ε))
    _ = (|(k : ℝ)| + 1) * ε := by
      rw [add_mul, one_mul, add_comm]

/-- A positive step `delta` and an interval `[a, b]` admit a subdivision of `[a, b]` into `N > 0`
equal pieces of width `w < delta`. -/
theorem exists_nat_step_lt_of_lt {a b delta : ℝ} (hab : a < b) (hdelta : 0 < delta) :
    ∃ (N : ℕ) (w : ℝ), 0 < N ∧ 0 < w ∧ w < delta ∧ b = a + N * w := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / delta)
  have hNpos : 0 < N := by
    by_contra h
    rw [Nat.pos_iff_ne_zero, not_not] at h
    rw [h, Nat.cast_zero] at hN
    exact absurd hN (not_lt.2 (div_nonneg (by linarith) hdelta.le))
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  refine ⟨N, (b - a) / N, hNpos, by have := sub_pos.2 hab; positivity, ?_, by field_simp; ring⟩
  rw [div_lt_iff₀ hNposR]
  rw [div_lt_iff₀ hdelta] at hN
  linarith

/-- An interval `[a, b]` with `a < b` admits a strictly increasing subdivision
`a = τ 0 < τ 1 < ⋯ < τ (k + 1) = b` all of whose steps are shorter than a given `delta > 0`. -/
theorem exists_strictMono_subdivision_mesh_lt {a b delta : ℝ} (hab : a < b)
    (hdelta : 0 < delta) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ℝ), StrictMono τ ∧ τ 0 = a ∧ τ (Fin.last (k + 1)) = b ∧
      ∀ i : Fin (k + 1), τ i.succ - τ i.castSucc < delta := by
  obtain ⟨N, w, hN, hw, hwδ, hb⟩ := exists_nat_step_lt_of_lt hab hdelta
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  -- The uniform subdivision `τ j = a + j * w` with `k + 1` pieces of width `w`.
  refine ⟨k, fun j ↦ a + j * w, fun i j hij ↦ ?_, by simp, by simpa using hb.symm, fun i ↦ ?_⟩
  · have : (i : ℝ) < j := by exact_mod_cast hij
    dsimp only
    gcongr
  · simpa [add_mul] using hwδ

/-- A segment of length `w` can be cut into equal pieces whose common length `w / m` is at most
`k` and at least `k / 2`, for every positive `k ≤ w`. -/
theorem exists_nat_div_le_and_le_two_mul {w k : ℝ} (hk : 0 < k) (hkw : k ≤ w) :
    ∃ m : ℕ, 0 < m ∧ w / m ≤ k ∧ k ≤ 2 * (w / m) := by
  obtain ⟨m, hm, hlt, hle⟩ := TauCeti.exists_pos_nat_mul_bounds (hk.le.trans hkw) hk
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨m, hm, (div_le_iff₀' hm').mpr hlt.le, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀' hm']
  linarith

/-- If `a < b` and `c < d`, then for every `δ > 0` the sides of the rectangle `[a, b] × [c, d]` can
be subdivided into pieces of length at most `δ`, so that in every cell of the grid neither side is
longer than twice the other. -/
theorem exists_balanced_grid {a b c d δ : ℝ} (hab : a < b) (hcd : c < d) (hδ : 0 < δ) :
    ∃ (x y : ℕ → ℝ) (m n : ℕ), StrictMono x ∧ StrictMono y ∧ x 0 = a ∧ x m = b ∧ y 0 = c ∧
      y n = d ∧ ∀ i j, x (i + 1) - x i ≤ δ ∧ y (j + 1) - y j ≤ δ ∧
        x (i + 1) - x i ≤ 2 * (y (j + 1) - y j) ∧ y (j + 1) - y j ≤ 2 * (x (i + 1) - x i) := by
  obtain ⟨n, k, -, hk, hkmin, rfl⟩ := exists_nat_step_lt_of_lt hcd (lt_min hδ (sub_pos.mpr hab))
  obtain ⟨hkδ, hkab⟩ := lt_min_iff.mp hkmin
  obtain ⟨m, hm, hle, hge⟩ := exists_nat_div_le_and_le_two_mul hk hkab.le
  have hxs (i : ℕ) : a + (i + 1 : ℕ) * ((b - a) / m) - (a + i * ((b - a) / m)) = (b - a) / m := by
    push_cast; ring
  have hys (j : ℕ) : c + (j + 1 : ℕ) * k - (c + j * k) = k := by push_cast; ring
  refine ⟨fun i ↦ a + i * ((b - a) / m), fun j ↦ c + j * k, m, n,
    strictMono_nat_of_lt_succ fun i ↦ by linarith [hxs i],
    strictMono_nat_of_lt_succ fun j ↦ by linarith [hys j], by simp, by field_simp; ring,
    by simp, rfl, fun i j ↦ ?_⟩
  rw [hxs, hys]
  exact ⟨hle.trans hkδ.le, hkδ.le, by linarith, hge⟩

/-- A point `t` of `[a, b]` lies less than one mesh width to the right of a point of the uniform
grid with `n + 1` cells. -/
theorem exists_interval_grid_point {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (n : ℕ) :
    ∃ k ∈ Finset.range (n + 2), a + k * ((b - a) / (n + 1)) ∈ Icc a t ∧
      t - (a + k * ((b - a) / (n + 1))) < (b - a) / (n + 1) := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hh0 : 0 < (b - a) / (n + 1) := div_pos (sub_pos.2 hab) hn1
  have hta : 0 ≤ (t - a) / ((b - a) / (n + 1)) := div_nonneg (sub_nonneg.2 ht.1) hh0.le
  have hk1 := (le_div_iff₀ hh0).1 (Nat.floor_le hta)
  have hk2 := (div_lt_iff₀ hh0).1 (Nat.lt_floor_add_one ((t - a) / ((b - a) / (n + 1))))
  have hkn : ⌊(t - a) / ((b - a) / (n + 1))⌋₊ ≤ n + 1 := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hh0, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hn1.ne']
    linarith [ht.2]
  refine ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le hkn), ⟨?_, ?_⟩, ?_⟩
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊(t - a) / ((b - a) / (n + 1))⌋₊) hh0.le
    linarith
  · linarith
  · linarith

end Real
