/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.SlopeData.Compressed
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Raw finite slope data

`TauCeti.RawFiniteSlopeData` stores an anchor and nondecreasing positive-length segments.
Its `heights` and `normalize` use `TauCeti.FiniteSlopeData` and its compression.
`TauCeti.FiniteCompressedSlopeData.toRaw` lists the supported slopes in order.

## References

* [Mathlib PR 38050](https://github.com/leanprover-community/mathlib4/pull/38050) is the source
  of the segment-record design (revision `f4871d51724c51679899f8ca34bddde1f7006183`).
-/

public section

namespace TauCeti

/-- An anchored list of positive-length segments with nondecreasing slopes.
An empty `segments` list presents a singleton at the anchor. -/
@[ext]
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

section Preorder
variable {Γ : Type*} [Preorder Γ] (d : RawFiniteSlopeData Γ)

/-- The list of unit slopes, repeating each segment slope by its horizontal length. -/
def unitSlopes : List Γ := d.segments.flatMap fun s ↦ List.replicate (s.2 : ℕ) s.1

/-- The expansion rule for `unitSlopes` in terms of the raw segments and their lengths. -/
theorem unitSlopes_eq_flatMap :
    d.unitSlopes = d.segments.flatMap (fun s ↦ List.replicate (s.2 : ℕ) s.1) := (rfl)

/-- The number of unit slopes is the sum of the raw segment lengths. -/
@[simp]
theorem unitSlopes_length : d.unitSlopes.length = (d.segments.map fun s ↦ (s.2 : ℕ)).sum := by
  simp only [unitSlopes_eq_flatMap, List.length_flatMap, List.length_replicate]

/-- Expanding sorted raw segments gives a nondecreasing list of unit slopes. -/
theorem pairwise_unitSlopes : d.unitSlopes.Pairwise (· ≤ ·) := by
  rw [unitSlopes_eq_flatMap, List.pairwise_flatMap]
  exact ⟨fun _ _ ↦ List.pairwise_replicate_of_refl, d.sorted.imp (by
    intro a b hab x hx y hy
    simpa only [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy] using hab)⟩

/-- The nondecreasing unit-slope presentation of a raw list, with the same anchor. -/
def toFiniteSlopeData : FiniteSlopeData Γ where
  start := d.start
  initialHeight := d.initialHeight
  length := d.unitSlopes.length
  slope := d.unitSlopes.get
  monotone _ _ hij := d.pairwise_unitSlopes.rel_get_of_le hij

/-- The projection rule for `start` after converting raw data to `FiniteSlopeData`. -/
@[simp]
theorem toFiniteSlopeData_start : d.toFiniteSlopeData.start = d.start := (rfl)

/-- Unit expansion keeps the anchor height `initialHeight`. -/
@[simp]
theorem toFiniteSlopeData_initialHeight :
    d.toFiniteSlopeData.initialHeight = d.initialHeight := (rfl)

/-- The projection rule for the length of the unit expansion, in terms of `unitSlopes`. -/
@[simp]
theorem toFiniteSlopeData_length : d.toFiniteSlopeData.length = d.unitSlopes.length := (rfl)

/-- Unit expansion reads the slope at the corresponding index of `unitSlopes`. -/
@[simp]
theorem toFiniteSlopeData_slope (i : Fin d.toFiniteSlopeData.length) :
    d.toFiniteSlopeData.slope i = d.unitSlopes.get (Fin.cast d.toFiniteSlopeData_length i) := (rfl)

/-- Expansion enumerates precisely the raw unit slopes in order. -/
theorem toFiniteSlopeData_slopes : List.ofFn d.toFiniteSlopeData.slope = d.unitSlopes := by
  rw [List.ofFn_congr d.toFiniteSlopeData_length]
  simpa only [toFiniteSlopeData_slope, Fin.cast_cast, Fin.cast_eq_self] using
    (List.ofFn_get d.unitSlopes)

/-- The sum of unit slopes equals the total contribution of each raw segment. -/
theorem sum_unitSlopes [AddMonoid Γ] :
    d.unitSlopes.sum = (d.segments.map fun s ↦ (s.2 : ℕ) • s.1).sum := by
  simp only [unitSlopes_eq_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def, List.sum_replicate]

/-- The anchor height plus cumulative unit-slope sums on the finite domain, and `⊤` outside it. -/
def heights [AddCommMonoid Γ] : ℕ → WithTop Γ := d.toFiniteSlopeData.heights

/-- Unit expansion represents the same height function as the raw data. -/
@[simp]
theorem toFiniteSlopeData_heights [AddCommMonoid Γ] :
    d.toFiniteSlopeData.heights = d.heights := (rfl)

/-- On the domain, `heights` adds the corresponding prefix sum of unit slopes to the anchor. -/
theorem heights_def [AddCommMonoid Γ] (n : ℕ) :
    d.heights n = if d.start ≤ n ∧ n ≤ d.start + d.unitSlopes.length then
      ↑(d.initialHeight + prefixSum (n - d.start) d.unitSlopes.get) else ⊤ := by
  have hprefix (k : ℕ) : prefixSum k d.toFiniteSlopeData.slope = prefixSum k d.unitSlopes.get := by
    simp only [prefixSum_def]
    exact Finset.sum_equiv (finCongr d.toFiniteSlopeData_length)
      (by simp) fun i _ ↦ d.toFiniteSlopeData_slope i
  simp only [← toFiniteSlopeData_heights, FiniteSlopeData.heights_def, hprefix,
    toFiniteSlopeData_start, toFiniteSlopeData_initialHeight, toFiniteSlopeData_length]

/-- The height at the first index is the initial height. -/
@[simp]
theorem heights_start [AddCommMonoid Γ] : d.heights d.start = (d.initialHeight : WithTop Γ) := by
  simpa only [toFiniteSlopeData_heights, toFiniteSlopeData_start, toFiniteSlopeData_initialHeight]
    using d.toFiniteSlopeData.heights_start

/-- At the right endpoint each slope contributes its horizontal length times its value. -/
@[simp]
theorem heights_start_add_length [AddCommMonoid Γ] :
    d.heights (d.start + (d.segments.map fun s ↦ (s.2 : ℕ)).sum) =
      ↑(d.initialHeight + (d.segments.map fun s ↦ (s.2 : ℕ) • s.1).sum) := by
  have h := d.toFiniteSlopeData.heights_start_add_length
  rw [← List.sum_ofFn, toFiniteSlopeData_slopes] at h
  simpa only [toFiniteSlopeData_heights, toFiniteSlopeData_start, toFiniteSlopeData_initialHeight,
    toFiniteSlopeData_length, unitSlopes_length, sum_unitSlopes] using h

variable [DecidableEq Γ]

/-- Collect the total horizontal length of each slope, keeping the anchor. -/
noncomputable def normalize : FiniteCompressedSlopeData Γ := d.toFiniteSlopeData.compress

/-- Normalization keeps the first abscissa `start`. -/
@[simp]
theorem normalize_start : d.normalize.start = d.start := d.toFiniteSlopeData.compress_start

/-- Normalization keeps the anchor height `initialHeight`. -/
@[simp]
theorem normalize_initialHeight : d.normalize.initialHeight = d.initialHeight :=
  d.toFiniteSlopeData.compress_initialHeight

/-- The normalized length at `m` is the sum of the lengths of raw segments with slope `m`. -/
@[simp]
theorem normalize_lengths (m : Γ) :
    d.normalize.lengths m = (d.segments.map fun s ↦ if s.1 = m then (s.2 : ℕ) else 0).sum := by
  rw [normalize, FiniteSlopeData.compress_lengths, FiniteSlopeData.slopeMultiset_def,
    toFiniteSlopeData_slopes, Multiset.coe_count]
  rw [unitSlopes_eq_flatMap, List.count_flatMap]
  exact congrArg List.sum <| List.map_congr_left fun s _ ↦ by
    simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]

end Preorder

variable {Γ : Type*} [LinearOrder Γ]

/-- Normalization preserves the entire `heights` sequence, including outside the finite domain. -/
@[simp]
theorem heights_normalize [AddCommMonoid Γ] (d : RawFiniteSlopeData Γ) :
    d.normalize.heights = d.heights := by
  rw [normalize, FiniteSlopeData.heights_compress, toFiniteSlopeData_heights]

/-- Two raw presentations have the same heights exactly when their normalizations agree. -/
theorem heights_eq_heights_iff_normalize_eq [AddCancelCommMonoid Γ]
    {d e : RawFiniteSlopeData Γ} : d.heights = e.heights ↔ d.normalize = e.normalize := by
  rw [← d.heights_normalize, ← e.heights_normalize]
  exact FiniteCompressedSlopeData.heights_injective.eq_iff

end RawFiniteSlopeData

namespace FiniteCompressedSlopeData
variable {Γ : Type*} [LinearOrder Γ] (c : FiniteCompressedSlopeData Γ)

/-- List the supported slopes in increasing order with their positive horizontal lengths. -/
noncomputable def toRaw : RawFiniteSlopeData Γ where
  start := c.start
  initialHeight := c.initialHeight
  segments := List.ofFn fun i ↦ (c.segmentSlope i, c.segmentLength i)
  sorted := List.pairwise_ofFn.mpr fun _ _ hij ↦ c.strictMono_segmentSlope.monotone hij.le

/-- The projection rule for `toRaw.segments` in terms of the compressed support enumeration. -/
@[simp]
theorem toRaw_segments :
    c.toRaw.segments = List.ofFn fun i ↦ (c.segmentSlope i, c.segmentLength i) := (rfl)

/-- The raw presentation keeps the starting index. -/
@[simp]
theorem toRaw_start : c.toRaw.start = c.start := (rfl)

/-- The raw presentation keeps the initial height. -/
@[simp]
theorem toRaw_initialHeight : c.toRaw.initialHeight = c.initialHeight := (rfl)

/-- Listing the supported segments and normalizing recovers the compressed data. -/
@[simp]
theorem normalize_toRaw : c.toRaw.normalize = c := by
  refine FiniteCompressedSlopeData.ext
    (by simp only [RawFiniteSlopeData.normalize_start, toRaw_start])
    (by simp only [RawFiniteSlopeData.normalize_initialHeight, toRaw_initialHeight]) ?_
  ext m
  have hs : Finset.univ.image c.segmentSlope = c.lengths.support := Finset.coe_injective (by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using c.range_segmentSlope)
  simp only [RawFiniteSlopeData.normalize_lengths, toRaw_segments, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, coe_segmentLength]
  rw [← Finset.sum_image (f := fun x ↦ if x = m then c.lengths x else 0)
    c.strictMono_segmentSlope.injective.injOn, hs, Finset.sum_ite_eq']
  exact ite_eq_left_iff.mpr fun h ↦ (Finsupp.notMem_support_iff.mp h).symm

end FiniteCompressedSlopeData
end TauCeti
