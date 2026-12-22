/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Tessellation.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.Convex.Exposed

/-!
# Examples: the tessellation of the real line by unit intervals

The intervals `[n, n + 1]`, `n ∈ ℤ`, form a tessellation of `ℝ`
(`TauCeti.isTessellation_range_unitIntervalCell`). It is face-to-face, since two of its cells
meet in a common endpoint or not at all, and it is normal
(`TauCeti.isNormal_range_unitIntervalCell`): its vertices are the integers, each of which lies in
exactly the `2 = 1 - 0 + 1` cells `[j - 1, j]` and `[j, j + 1]`, and each cell is its own
`1`-face, which lies in one cell.
-/

public section

open Set TopologicalSpace

namespace TauCeti

/-- The cell `[n, n + 1]` of the tessellation of `ℝ` by unit intervals. -/
def unitIntervalCell (n : ℤ) : NonemptyCompacts ℝ :=
  ⟨⟨Icc (n : ℝ) (n + 1), isCompact_Icc⟩, nonempty_Icc.2 (by linarith)⟩

/-- The cell `unitIntervalCell n` is the interval `[n, n + 1]`. -/
@[simp]
theorem coe_unitIntervalCell (n : ℤ) : (unitIntervalCell n : Set ℝ) = Icc (n : ℝ) (n + 1) :=
  (rfl)

/-- Distinct integers give distinct unit intervals. -/
theorem unitIntervalCell_injective : Function.Injective unitIntervalCell := by
  intro m n h
  have h' := congrArg (fun K : NonemptyCompacts ℝ ↦ (K : Set ℝ)) h
  simp only [coe_unitIntervalCell] at h'
  exact_mod_cast ((Icc_eq_Icc_iff (by linarith)).1 h').1

/-- The unit intervals form a locally finite family. -/
theorem locallyFinite_unitIntervalCell :
    LocallyFinite fun n : ℤ ↦ (unitIntervalCell n : Set ℝ) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (finite_Icc (⌊x⌋ - 1) (⌊x⌋ + 1)).subset ?_⟩
  rintro n ⟨z, hz, hz1, hz2⟩
  simp only [coe_unitIntervalCell] at hz
  have h1 : ((⌊x⌋ - 2 : ℤ) : ℝ) < n := by
    push_cast
    linarith [Int.floor_le x, hz.2]
  have h2 : (n : ℝ) < ((⌊x⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.lt_floor_add_one x, hz.1]
  have h1' : ⌊x⌋ - 2 < n := by exact_mod_cast h1
  have h2' : n < ⌊x⌋ + 2 := by exact_mod_cast h2
  exact ⟨by omega, by omega⟩

/-- The unit intervals `[n, n + 1]`, `n ∈ ℤ`, form a tessellation of `ℝ`. -/
theorem isTessellation_range_unitIntervalCell : IsTessellation (range unitIntervalCell) where
  locallyFinite := by
    have hfun : (fun K : range unitIntervalCell ↦ ((K : NonemptyCompacts ℝ) : Set ℝ)) =
        (fun n ↦ (unitIntervalCell n : Set ℝ)) ∘
          (Equiv.ofInjective _ unitIntervalCell_injective).symm := by
      funext K
      simp only [Function.comp_apply, Equiv.apply_ofInjective_symm]
    rw [hfun]
    exact locallyFinite_unitIntervalCell.comp_injective (Equiv.symm _).injective
  convex := by
    rintro _ ⟨n, rfl⟩
    simpa using convex_Icc (n : ℝ) (n + 1)
  interior_nonempty := by
    rintro _ ⟨n, rfl⟩
    rw [coe_unitIntervalCell, interior_Icc]
    exact nonempty_Ioo.2 (by linarith)
  biUnion_eq_univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion₂.2 ⟨unitIntervalCell ⌊x⌋, mem_range_self _, ?_⟩
    rw [coe_unitIntervalCell]
    exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  pairwise_disjoint_interior := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (h ▸ rfl)
    simp only [coe_unitIntervalCell, interior_Icc]
    refine disjoint_left.2 fun z hzm hzn ↦ hmn ?_
    have h1 : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [hzm.1, hzn.2]
    have h2 : (n : ℝ) < ((m + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [hzn.1, hzm.2]
    have h1' : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega

/-- The tessellation of `ℝ` by unit intervals is face-to-face: two cells are equal, meet in a
common endpoint, or are disjoint. -/
theorem isFaceToFace_range_unitIntervalCell : IsFaceToFace (range unitIntervalCell) := by
  rw [isFaceToFace_iff]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  simp only [coe_unitIntervalCell]
  obtain h | rfl | rfl | rfl | h : n + 1 < m ∨ n + 1 = m ∨ n = m ∨ n = m + 1 ∨ m + 1 < n := by
    omega
  · have h' : ((n + 1 : ℤ) : ℝ) < m := by exact_mod_cast h
    push_cast at h'
    rw [show Icc (m : ℝ) (m + 1) ∩ Icc (n : ℝ) (n + 1) = ∅ from
      eq_empty_of_forall_notMem fun z hz ↦ by linarith [hz.1.1, hz.2.2]]
    exact isExposed_empty
  · -- The cells `[n + 1, n + 2]` and `[n, n + 1]` meet in the left endpoint of the first.
    push_cast
    rw [show Icc ((n : ℝ) + 1) (n + 1 + 1) ∩ Icc (n : ℝ) (n + 1) = {(n : ℝ) + 1} by
        ext z
        simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, -⟩, -, h2⟩
          linarith
        · rintro rfl
          exact ⟨⟨le_rfl, by linarith⟩, by linarith, le_rfl⟩]
    rw [← segment_eq_Icc (show (n : ℝ) + 1 ≤ n + 1 + 1 by linarith), segment_symm]
    exact ContinuousLinearMap.isExposed_segment_singleton_right (ContinuousLinearMap.id ℝ ℝ)
      (by simp)
  · rw [inter_self]
    exact IsExposed.refl _
  · -- The cells `[m, m + 1]` and `[m + 1, m + 2]` meet in the right endpoint of the first.
    push_cast
    rw [show Icc (m : ℝ) (m + 1) ∩ Icc ((m : ℝ) + 1) (m + 1 + 1) = {(m : ℝ) + 1} by
        ext z
        simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
        constructor
        · rintro ⟨⟨-, h1⟩, h2, -⟩
          linarith
        · rintro rfl
          exact ⟨⟨by linarith, le_rfl⟩, le_rfl, by linarith⟩]
    rw [← segment_eq_Icc (show (m : ℝ) ≤ m + 1 by linarith)]
    exact ContinuousLinearMap.isExposed_segment_singleton_right (ContinuousLinearMap.id ℝ ℝ)
      (by simp)
  · have h' : ((m + 1 : ℤ) : ℝ) < n := by exact_mod_cast h
    push_cast at h'
    rw [show Icc (m : ℝ) (m + 1) ∩ Icc (n : ℝ) (n + 1) = ∅ from
      eq_empty_of_forall_notMem fun z hz ↦ by linarith [hz.1.2, hz.2.1]]
    exact isExposed_empty

/-- The integer `j` lies in exactly two unit intervals, `[j - 1, j]` and `[j, j + 1]`. -/
theorem setOf_int_mem_unitIntervalCell (j : ℤ) :
    {K ∈ range unitIntervalCell | (j : ℝ) ∈ (K : Set ℝ)} =
      {unitIntervalCell (j - 1), unitIntervalCell j} := by
  ext K
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩
    rw [coe_unitIntervalCell] at hi
    have h1 : i ≤ j := by exact_mod_cast hi.1
    have h2 : (j : ℝ) ≤ ((i + 1 : ℤ) : ℝ) := by
      push_cast
      exact hi.2
    have h2' : j ≤ i + 1 := by exact_mod_cast h2
    obtain rfl | rfl : i = j - 1 ∨ i = j := by omega
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    · refine ⟨mem_range_self _, ?_⟩
      rw [coe_unitIntervalCell]
      push_cast
      constructor <;> linarith
    · refine ⟨mem_range_self _, ?_⟩
      rw [coe_unitIntervalCell]
      constructor <;> linarith

/-- The tessellation of `ℝ` by unit intervals is normal: each integer lies in exactly two cells,
and each cell is its own `1`-face and lies in one cell. -/
theorem isNormal_range_unitIntervalCell : IsNormal (range unitIntervalCell) where
  isFaceToFace := isFaceToFace_range_unitIntervalCell
  encard_setOf_subset := by
    intro k F hF
    rw [Module.finrank_self]
    obtain hk | rfl | rfl : 1 < k ∨ k = 0 ∨ k = 1 := by omega
    · rw [tessFaces_eq_empty_of_finrank_lt (by rwa [Module.finrank_self])] at hF
      exact absurd hF (notMem_empty F)
    · -- A vertex is a single endpoint `j` of a cell, which lies in `[j - 1, j]` and `[j, j + 1]`.
      obtain ⟨_, ⟨m, rfl⟩, hFm⟩ := mem_tessFaces.1 hF
      obtain ⟨hFm, hF0⟩ := mem_faces.1 hFm
      have hsub : (F : Set ℝ).Subsingleton :=
        (vectorSpan_eq_bot_iff_subsingleton ℝ).1 (Submodule.finrank_eq_zero.1 hF0)
      obtain ⟨z, hz⟩ := F.nonempty
      have hFz : (F : Set ℝ) = {z} := hsub.eq_singleton_of_mem hz
      have hext : z ∈ extremePoints ℝ (Icc (m : ℝ) (m + 1)) := by
        rw [← isExtreme_singleton, ← hFz, ← coe_unitIntervalCell]
        exact hFm.isExtreme
      rw [extremePoints_Icc (by linarith)] at hext
      obtain ⟨j, rfl⟩ : ∃ j : ℤ, z = j := by
        rcases hext with rfl | rfl
        exacts [⟨m, rfl⟩, ⟨m + 1, by push_cast; ring⟩]
      have hcells : {K ∈ range unitIntervalCell | (F : Set ℝ) ⊆ K} =
          {unitIntervalCell (j - 1), unitIntervalCell j} := by
        simp only [hFz, singleton_subset_iff, setOf_int_mem_unitIntervalCell]
      rw [hcells, encard_pair (unitIntervalCell_injective.ne (by omega))]
      rfl
    · -- A `1`-face is a cell, and the only cell containing it is itself.
      have hT := isTessellation_range_unitIntervalCell
      have hfaces := hT.tessFaces_finrank
      rw [Module.finrank_self] at hfaces
      rw [hfaces] at hF
      rw [hT.setOf_subset_eq_singleton hF, encard_singleton]
      rfl

end TauCeti
