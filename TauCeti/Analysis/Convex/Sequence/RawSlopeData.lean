/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.SlopeData.Compressed
public import Mathlib.Data.PNat.Basic

/-!
# Raw finite slope data

`TauCeti.RawFiniteSlopeData` presents a finite polygon by an anchor and a list of
positive-length segments with nondecreasing slopes. Its `heights` use the cumulative sums
of `TauCeti.FiniteSlopeData`, and `normalize` uses that presentation's compression to
merge adjacent equal slopes without changing the heights.
-/

public section

namespace TauCeti

/-- An anchored list of positive-length segments with nondecreasing slopes.
An empty `segments` list presents a singleton at the anchor. -/
structure RawFiniteSlopeData (Γ : Type*) [Preorder Γ] where
  /-- The first abscissa. -/
  start : ℕ
  /-- The height at `start`. -/
  initialHeight : Γ
  /-- The segments from left to right, each given by its slope and positive length. -/
  segments : List (Γ × ℕ+)
  /-- Slopes are nondecreasing, so equal slopes occur in contiguous runs in a linear order. -/
  sorted : segments.Pairwise (fun a b ↦ a.1 ≤ b.1)

namespace RawFiniteSlopeData

variable {Γ : Type*}

/-- The list of unit slopes, repeating each segment slope by its horizontal length. -/
def unitSlopes [Preorder Γ] (d : RawFiniteSlopeData Γ) : List Γ :=
  d.segments.flatMap fun s ↦ List.replicate (s.2 : ℕ) s.1

/-- Each raw segment contributes its slope once for each unit of horizontal length. -/
theorem unitSlopes_eq_flatMap [Preorder Γ] (d : RawFiniteSlopeData Γ) :
    d.unitSlopes = d.segments.flatMap (fun s ↦ List.replicate (s.2 : ℕ) s.1) := by
  rw [unitSlopes]

/-- The number of unit slopes is the sum of the raw segment lengths. -/
@[simp]
theorem unitSlopes_length [Preorder Γ] (d : RawFiniteSlopeData Γ) :
    d.unitSlopes.length = (d.segments.map fun s ↦ (s.2 : ℕ)).sum := by
  simp only [unitSlopes_eq_flatMap, List.length_flatMap, List.length_replicate]

/-- The nondecreasing unit-slope presentation of a raw list, with the same anchor. -/
def toFiniteSlopeData [Preorder Γ] (d : RawFiniteSlopeData Γ) : FiniteSlopeData Γ where
  start := d.start
  initialHeight := d.initialHeight
  length := d.unitSlopes.length
  slope := d.unitSlopes.get
  monotone _ _ hij :=
    have h : d.unitSlopes.Pairwise (· ≤ ·) := List.pairwise_flatMap.mpr
      ⟨fun _ _ ↦ List.pairwise_replicate_of_refl, d.sorted.imp (by
        intro a b hab x hx y hy
        rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
        exact hab)⟩
    h.rel_get_of_le hij

section Preorder

variable [Preorder Γ] (d : RawFiniteSlopeData Γ)

/-- Unit expansion keeps the first abscissa `start`. -/
@[simp]
theorem toFiniteSlopeData_start : d.toFiniteSlopeData.start = d.start := by
  rw [toFiniteSlopeData]

/-- Unit expansion keeps the anchor height `initialHeight`. -/
@[simp]
theorem toFiniteSlopeData_initialHeight : d.toFiniteSlopeData.initialHeight = d.initialHeight := by
  rw [toFiniteSlopeData]

/-- Unit expansion has one edge for each member of `unitSlopes`, counted with repetition. -/
@[simp]
theorem toFiniteSlopeData_length : d.toFiniteSlopeData.length = d.unitSlopes.length := by
  rw [toFiniteSlopeData]

/-- Unit expansion reads the slope at the corresponding index of `unitSlopes`. -/
@[simp]
theorem toFiniteSlopeData_slope (i : Fin d.toFiniteSlopeData.length) :
    d.toFiniteSlopeData.slope i = d.unitSlopes.get (Fin.cast d.toFiniteSlopeData_length i) := by
  obtain ⟨i, hi⟩ := i
  exact congrArg d.unitSlopes.get (Fin.ext rfl)

end Preorder

/-- The anchor height plus cumulative slope sums on the finite domain, and `⊤` outside it. -/
def heights [Preorder Γ] [AddCommMonoid Γ] (d : RawFiniteSlopeData Γ) : ℕ → WithTop Γ :=
  d.toFiniteSlopeData.heights

/-- On the domain, `heights` adds the corresponding prefix sum of unit slopes to the anchor. -/
@[simp]
theorem heights_apply [Preorder Γ] [AddCommMonoid Γ] (d : RawFiniteSlopeData Γ) (n : ℕ) :
    d.heights n =
      if d.start ≤ n ∧ n ≤ d.start + d.unitSlopes.length then
        ↑(d.initialHeight + prefixSum (n - d.start) d.unitSlopes.get)
      else ⊤ := by
  rw [heights, FiniteSlopeData.heights_def, toFiniteSlopeData]

section PartialOrder

variable [PartialOrder Γ] (d : RawFiniteSlopeData Γ)

/-- Merge each contiguous run of equal slopes by adding lengths, keeping the anchor. -/
noncomputable def normalize : FiniteCompressedSlopeData Γ :=
  @FiniteSlopeData.compress Γ _ (Classical.decEq Γ) d.toFiniteSlopeData

/-- Normalization keeps the first abscissa `start`. -/
@[simp]
theorem normalize_start : d.normalize.start = d.start :=
  @FiniteSlopeData.compress_start Γ _ (Classical.decEq Γ) d.toFiniteSlopeData

/-- Normalization keeps the anchor height `initialHeight`. -/
@[simp]
theorem normalize_initialHeight : d.normalize.initialHeight = d.initialHeight :=
  @FiniteSlopeData.compress_initialHeight Γ _ (Classical.decEq Γ) d.toFiniteSlopeData

open scoped Classical in
/-- The normalized length at `m` is the sum of the lengths of raw segments with slope `m`. -/
@[simp]
theorem normalize_lengths (m : Γ) :
    d.normalize.lengths m = (d.segments.map fun s ↦ if s.1 = m then (s.2 : ℕ) else 0).sum := by
  let : DecidableEq Γ := Classical.decEq Γ
  have h : d.normalize.lengths m = d.toFiniteSlopeData.slopeMultiset.count m :=
    d.toFiniteSlopeData.compress_lengths m
  rw [h, FiniteSlopeData.slopeMultiset_def]
  have hList : List.ofFn d.toFiniteSlopeData.slope = d.unitSlopes :=
    List.ofFn_get _
  rw [hList]
  rw [Multiset.coe_count, unitSlopes_eq_flatMap, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]

end PartialOrder

/-- Normalization preserves the entire `heights` sequence, including outside the finite domain. -/
@[simp]
theorem heights_normalize [LinearOrder Γ] [AddCommMonoid Γ] (d : RawFiniteSlopeData Γ) :
    d.normalize.heights = d.heights := by
  have h : Classical.decEq Γ = (inferInstance : DecidableEq Γ) := Subsingleton.elim _ _
  rw [normalize, h, FiniteSlopeData.heights_compress, heights]

end RawFiniteSlopeData
end TauCeti
