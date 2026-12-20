/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Basic

/-!
# Nesting of shifted dyadic intervals

On a compatible dyadic grid, a finer cell meeting a coarser one is contained in it.
Consequently distinct cells are disjoint or one lies in a half of the other. These
facts give cancellation of the corresponding Haar projections on the line.
-/

public section

open Set

namespace TauCeti

/-- Grid points in the same generation have the order of their integer indices. -/
@[simp]
theorem dyadicGridPoint_le_dyadicGridPoint_iff (b : ℤ → ℝ) (k i j : ℤ) :
    dyadicGridPoint b k i ≤ dyadicGridPoint b k j ↔ i ≤ j := by
  rw [← le_dyadicGridIndex_iff, dyadicGridIndex_dyadicGridPoint]

/-- A finer cell that meets a coarser cell lies entirely in it. -/
theorem IsDyadicOffset.dyadicGridCell_subset_of_mem {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    {k l i j : ℤ} (hkl : k ≤ l) {x : ℝ}
    (hx : x ∈ dyadicGridCell b l j) (hy : x ∈ dyadicGridCell b k i) :
    dyadicGridCell b l j ⊆ dyadicGridCell b k i := by
  obtain ⟨a, ha⟩ := hb.exists_dyadicGridPoint_eq hkl i
  obtain ⟨c, hc⟩ := hb.exists_dyadicGridPoint_eq hkl (i + 1)
  have hy' := mem_dyadicGridCell.mp hy
  have haj : a ≤ j := by
    have h := le_dyadicGridIndex_iff.mpr (ha ▸ hy'.1)
    rwa [dyadicGridIndex_eq_iff.mpr hx] at h
  have hjc : j < c := by
    have h := dyadicGridIndex_lt_iff.mpr (hc ▸ hy'.2)
    rwa [dyadicGridIndex_eq_iff.mpr hx] at h
  intro y hyt
  have hyt' := mem_dyadicGridCell.mp hyt
  apply mem_dyadicGridCell.mpr
  rw [ha, hc]
  exact ⟨((dyadicGridPoint_le_dyadicGridPoint_iff b l a j).mpr haj).trans hyt'.1,
    hyt'.2.trans_le
      ((dyadicGridPoint_le_dyadicGridPoint_iff b l (j + 1) c).mpr (by omega))⟩

/-- At ordered generations, a finer cell is contained in a given coarser cell or disjoint
from it. -/
theorem IsDyadicOffset.dyadicGridCell_subset_or_disjoint {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) {k l : ℤ} (hkl : k ≤ l) (i j : ℤ) :
    dyadicGridCell b l j ⊆ dyadicGridCell b k i ∨
      Disjoint (dyadicGridCell b l j) (dyadicGridCell b k i) := by
  by_cases h : Disjoint (dyadicGridCell b l j) (dyadicGridCell b k i)
  · exact Or.inr h
  · obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp h
    exact Or.inl (hb.dyadicGridCell_subset_of_mem hkl hx hy)

/-- A strictly finer cell is contained in one half of a coarser cell or is disjoint from
the entire coarser cell. The half-open convention makes this hold pointwise. -/
theorem IsDyadicOffset.dyadicGridCell_subset_half_or_disjoint {b : ℤ → ℝ}
    (hb : IsDyadicOffset b) {k l : ℤ} (hkl : k < l) (i j : ℤ) :
    dyadicGridCell b l j ⊆
        Ico (dyadicGridPoint b k i) (dyadicGridPoint b k i + (2 : ℝ) ^ (-k) / 2) ∨
      dyadicGridCell b l j ⊆
        Ico (dyadicGridPoint b k i + (2 : ℝ) ^ (-k) / 2)
          (dyadicGridPoint b k i + (2 : ℝ) ^ (-k)) ∨
      Disjoint (dyadicGridCell b l j) (dyadicGridCell b k i) := by
  obtain ⟨c, hL, hR⟩ := hb.dyadicGridCell_halves k i
  rcases hb.dyadicGridCell_subset_or_disjoint (by omega : k + 1 ≤ l) c j with h | hL'
  · exact Or.inl (hL ▸ h)
  rcases hb.dyadicGridCell_subset_or_disjoint (by omega : k + 1 ≤ l) (c + 1) j with h | hR'
  · exact Or.inr (Or.inl (hR ▸ h))
  refine Or.inr (Or.inr ?_)
  have hC : dyadicGridCell b k i =
      dyadicGridCell b (k + 1) c ∪ dyadicGridCell b (k + 1) (c + 1) := by
    rw [hL, hR, dyadicGridCell_eq_Ico, Ico_union_Ico_eq_Ico] <;>
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-k)]
  rw [hC]
  exact hL'.union_right hR'

end TauCeti
