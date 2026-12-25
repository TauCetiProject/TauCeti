/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Tessellation.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts

import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.Convex.Exposed

/-!
# Examples: the tessellation of the real line by unit intervals

The intervals `[n, n + 1]`, `n ∈ ℤ`, form a tessellation of `ℝ`
(`TauCeti.isTessellation_range_unitIntervalCell`). It is face-to-face, since two of its cells
meet in a common endpoint or not at all, and it is normal
(`TauCeti.isNormal_range_unitIntervalCell`): its vertices are the integers, each of which lies in
exactly the `2 = 1 - 0 + 1` cells `[j - 1, j]` and `[j, j + 1]`, and each cell is its own
`1`-face, which lies in one cell. Every face of a cell is the cell or one of its two endpoints
(`TauCeti.faces_unitIntervalCell_subset`), so the tessellation has countably many faces of each
dimension (`TauCeti.countable_tessFaces_range_unitIntervalCell`). Translating it by an integer
permutes its cells (`TauCeti.image_shift_intCast_range_unitIntervalCell`).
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

/-- The unit interval `[m, m + 1]` has nonempty interior. -/
theorem interior_nonempty_unitIntervalCell (m : ℤ) :
    (interior (unitIntervalCell m : Set ℝ)).Nonempty := by
  rw [coe_unitIntervalCell, interior_Icc]
  exact nonempty_Ioo.2 (by linarith)

/-- The unit intervals form a locally finite family. -/
theorem locallyFinite_unitIntervalCell :
    LocallyFinite fun n : ℤ ↦ (unitIntervalCell n : Set ℝ) :=
  locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
    (Filter.tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))

/-- The unit intervals `[n, n + 1]`, `n ∈ ℤ`, form a tessellation of `ℝ`. -/
theorem isTessellation_range_unitIntervalCell : IsTessellation (range unitIntervalCell) where
  locallyFinite := .of_comp_surjective rangeFactorization_surjective locallyFinite_unitIntervalCell
  convex := by
    rintro _ ⟨n, rfl⟩
    simpa using convex_Icc (n : ℝ) (n + 1)
  interior_nonempty := by
    rintro _ ⟨n, rfl⟩
    exact interior_nonempty_unitIntervalCell n
  biUnion_eq_univ := by
    simpa only [biUnion_range, coe_unitIntervalCell] using iUnion_Icc_intCast ℝ
  pairwise_disjoint_interior := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    simp only [coe_unitIntervalCell, interior_Icc]
    exact pairwise_disjoint_Ioo_intCast ℝ fun h ↦ hne (h ▸ rfl)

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
    rw [inter_comm, Icc_inter_Icc_eq_singleton (by linarith) (by linarith)]
    rw [← segment_eq_Icc (show (n : ℝ) + 1 ≤ n + 1 + 1 by linarith), segment_symm]
    exact ContinuousLinearMap.isExposed_segment_singleton_right (ContinuousLinearMap.id ℝ ℝ)
      (by simp)
  · rw [inter_self]
    exact IsExposed.refl _
  · -- The cells `[m, m + 1]` and `[m + 1, m + 2]` meet in the right endpoint of the first.
    push_cast
    rw [Icc_inter_Icc_eq_singleton (by linarith) (by linarith)]
    rw [← segment_eq_Icc (show (m : ℝ) ≤ m + 1 by linarith)]
    exact ContinuousLinearMap.isExposed_segment_singleton_right (ContinuousLinearMap.id ℝ ℝ)
      (by simp)
  · have h' : ((m + 1 : ℤ) : ℝ) < n := by exact_mod_cast h
    push_cast at h'
    rw [show Icc (m : ℝ) (m + 1) ∩ Icc (n : ℝ) (n + 1) = ∅ from
      eq_empty_of_forall_notMem fun z hz ↦ by linarith [hz.1.2, hz.2.1]]
    exact isExposed_empty

/-- The vertices of the unit interval `[m, m + 1]` are its endpoints. -/
theorem eq_or_eq_of_mem_faces_zero_unitIntervalCell {m : ℤ} {F : NonemptyCompacts ℝ}
    (hF : F ∈ faces 0 (unitIntervalCell m)) : F = {(m : ℝ)} ∨ F = {(m : ℝ) + 1} := by
  obtain ⟨hFm, hF0⟩ := mem_faces.1 hF
  obtain ⟨z, hz⟩ := F.nonempty
  have hFz : (F : Set ℝ) = {z} :=
    ((vectorSpan_eq_bot_iff_subsingleton ℝ).1
      (Submodule.finrank_eq_zero.1 hF0)).eq_singleton_of_mem hz
  have hext : z ∈ extremePoints ℝ (Icc (m : ℝ) (m + 1)) := by
    rw [← isExtreme_singleton, ← hFz, ← coe_unitIntervalCell]
    exact hFm.isExtreme
  rw [extremePoints_Icc (by linarith)] at hext
  have hF : F = {z} := NonemptyCompacts.ext (by rw [hFz, NonemptyCompacts.coe_singleton])
  rcases hext with rfl | rfl
  exacts [Or.inl hF, Or.inr hF]

/-- Every `k`-face of the unit interval `[m, m + 1]` is the interval itself or one of its two
endpoints. -/
theorem faces_unitIntervalCell_subset (k : ℕ) (m : ℤ) :
    faces k (unitIntervalCell m) ⊆ {unitIntervalCell m, {(m : ℝ)}, {(m : ℝ) + 1}} := by
  intro F hF
  obtain hk | rfl | rfl : 1 < k ∨ k = 0 ∨ k = 1 := by omega
  · rw [faces_eq_empty_of_finrank_lt (by rwa [Module.finrank_self])] at hF
    exact absurd hF (notMem_empty F)
  · exact Or.inr (eq_or_eq_of_mem_faces_zero_unitIntervalCell hF)
  · -- A `1`-face of a cell of the line is the cell itself.
    have h := faces_finrank (interior_nonempty_unitIntervalCell m)
    rw [Module.finrank_self] at h
    rw [h, mem_singleton_iff] at hF
    exact Or.inl hF

/-- The tessellation of the line by unit intervals has countably many `k`-faces. -/
theorem countable_tessFaces_range_unitIntervalCell (k : ℕ) :
    (tessFaces k (range unitIntervalCell)).Countable := by
  refine (countable_iUnion fun m : ℤ ↦ (toFinite
    ({unitIntervalCell m, {(m : ℝ)}, {(m : ℝ) + 1}} : Set (NonemptyCompacts ℝ))).countable).mono
    fun F hF ↦ ?_
  obtain ⟨_, ⟨m, rfl⟩, hFm⟩ := mem_tessFaces.1 hF
  exact mem_iUnion.2 ⟨m, faces_unitIntervalCell_subset k m hFm⟩

/-- Translating the unit intervals by an integer permutes them. -/
theorem image_shift_intCast_range_unitIntervalCell (n : ℤ) :
    (fun K ↦ NonemptyCompacts.shift ((n : ℝ), K)) '' range unitIntervalCell =
      range unitIntervalCell := by
  have h : (fun K ↦ NonemptyCompacts.shift ((n : ℝ), K)) ∘ unitIntervalCell =
      unitIntervalCell ∘ (· + n) := by
    funext m
    refine NonemptyCompacts.ext ?_
    simp only [Function.comp_apply, NonemptyCompacts.coe_shift, coe_unitIntervalCell,
      image_add_const_Icc, Int.cast_add]
    ring_nf
  rw [← range_comp, h, (add_right_surjective n).range_comp]

/-- The integer `j` lies in exactly two unit intervals, `[j - 1, j]` and `[j, j + 1]`. -/
theorem setOf_intCast_mem_unitIntervalCell (j : ℤ) :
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
      obtain ⟨j, hFz⟩ : ∃ j : ℤ, (F : Set ℝ) = {(j : ℝ)} := by
        rcases eq_or_eq_of_mem_faces_zero_unitIntervalCell hFm with rfl | rfl
        exacts [⟨m, NonemptyCompacts.coe_singleton _⟩,
          ⟨m + 1, by rw [NonemptyCompacts.coe_singleton]; push_cast; rfl⟩]
      have hcells : {K ∈ range unitIntervalCell | (F : Set ℝ) ⊆ K} =
          {unitIntervalCell (j - 1), unitIntervalCell j} := by
        simp only [hFz, singleton_subset_iff, setOf_intCast_mem_unitIntervalCell]
      rw [hcells, encard_pair (unitIntervalCell_injective.ne (by omega))]
      norm_num
    · -- A `1`-face is a cell, and the only cell containing it is itself.
      have hT := isTessellation_range_unitIntervalCell
      have hfaces := hT.tessFaces_finrank
      rw [Module.finrank_self] at hfaces
      rw [hfaces] at hF
      rw [hT.setOf_subset_eq_singleton hF, encard_singleton]
      norm_num

end TauCeti
