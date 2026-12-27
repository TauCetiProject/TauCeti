/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.SlopeData.TerminalRay
public import TauCeti.Analysis.Convex.Sequence.TerminalRay

/-!
# Changing the value monoid of compressed slope data

An order-preserving additive map can identify distinct slopes. For a finite polygon
`FiniteCompressedSlopeData.map` adds the lengths of segments with equal images using
`Finsupp.mapDomain`. For a polygon ending in a ray there is a further normalization.
After mapping unit slopes, `InfiniteSlopeData.toTerminalRay` absorbs every segment
whose slope maps to the new ray slope.
`TerminalRaySlopeData.map_prefix_lengths` describes this by erasing one entry from
the transported length function.

Both maps commute with expansion to unit slopes and act on heights by `WithTop.map`.
For rational presentations, use `Rat.castOrderAddMonoidHom ℝ` from
`TauCeti.Data.Rat.Cast.Order` to obtain real convex polygons. Since the cast is
strictly monotone, the terminal ray starts at the same index in the real polygon.
-/

public section

namespace TauCeti

variable {Γ Γ' Γ'' : Type*}

namespace FiniteCompressedSlopeData

section Map

variable [Preorder Γ] [Preorder Γ'] [Preorder Γ'']
  [AddZeroClass Γ] [AddZeroClass Γ'] [AddZeroClass Γ'']
  (d : FiniteCompressedSlopeData Γ) (f : Γ →+o Γ')

/-- Transport the anchor height and collect the lengths over each image slope. -/
noncomputable def map : FiniteCompressedSlopeData Γ' where
  start := d.start
  initialHeight := f d.initialHeight
  lengths := d.lengths.mapDomain f

@[simp] theorem map_start : (d.map f).start = d.start := (rfl)

@[simp] theorem map_initialHeight : (d.map f).initialHeight = f d.initialHeight := (rfl)

/-- Segments with equal image slopes contribute to a single length. -/
@[simp] theorem map_lengths : (d.map f).lengths = d.lengths.mapDomain f := (rfl)

@[simp] theorem map_id : d.map (OrderAddMonoidHom.id Γ) = d := by
  ext <;> simp

@[simp] theorem map_map (g : Γ' →+o Γ'') : (d.map f).map g = d.map (g.comp f) := by
  apply FiniteCompressedSlopeData.ext <;> simp [Finsupp.mapDomain_comp]

end Map

variable [LinearOrder Γ] [LinearOrder Γ'] [AddCommMonoid Γ] [AddCommMonoid Γ']
  (d : FiniteCompressedSlopeData Γ) (f : Γ →+o Γ')

/-- Expanding after transport gives the image of every unit slope, with repetitions. -/
@[simp] theorem expand_map : (d.map f).expand = d.expand.map f := by
  apply FiniteSlopeData.eq_of_slopeMultiset_eq (by simp) (by simp)
  simp [Finsupp.toMultiset_map]

/-- Transport acts pointwise on heights, including the infinite heights outside the domain. -/
@[simp] theorem heights_map (n : ℕ) :
    (d.map f).heights n = WithTop.map f (d.heights n) := by
  rw [heights_def, expand_map, FiniteSlopeData.heights_map, heights_def]

end FiniteCompressedSlopeData

/-- Compressing a mapped sequence merges exactly the same slopes as mapping its compression. -/
@[simp]
theorem FiniteSlopeData.compress_map [Preorder Γ] [Preorder Γ'] [DecidableEq Γ] [DecidableEq Γ']
    [AddCommMonoid Γ] [AddCommMonoid Γ'] (d : FiniteSlopeData Γ) (f : Γ →+o Γ') :
    (d.map f).compress = d.compress.map f := by
  have h : d.compress.lengths.toMultiset = d.slopeMultiset := by
    ext m
    rw [Finsupp.count_toMultiset, compress_lengths]
  ext m
  · simp
  · simp
  · rw [compress_lengths, slopeMultiset_map, ← h, Finsupp.toMultiset_map,
      Finsupp.count_toMultiset, FiniteCompressedSlopeData.map_lengths]

namespace InfiniteSlopeData

/-- Truncation commutes with changing the value monoid. -/
@[simp] theorem truncate_map [Preorder Γ] [Preorder Γ'] [AddCommMonoid Γ] [AddCommMonoid Γ']
    (d : InfiniteSlopeData Γ) (f : Γ →+o Γ') (n : ℕ) :
    (d.map f).truncate n = (d.truncate n).map f := by
  apply FiniteSlopeData.ext_of_slope (by simp) (by simp) (by simp)
  intro i
  simp

/-- Extending a truncation by one edge inserts the next unit slope. -/
theorem slopeMultiset_truncate_succ [Preorder Γ] (d : InfiniteSlopeData Γ) (n : ℕ) :
    (d.truncate (n + 1)).slopeMultiset = (d.truncate n).slopeMultiset + {d.slope n} := by
  have h (k : ℕ) : (d.truncate k).slopeMultiset =
      (List.ofFn fun i : Fin k => d.slope i : Multiset Γ) := by
    rw [FiniteSlopeData.slopeMultiset_def, List.ofFn_congr (d.truncate_length k)]
    simp
  rw [h, h, List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add,
    Multiset.coe_singleton]
  simp

end InfiniteSlopeData

namespace TerminalRaySlopeData

variable [LinearOrder Γ] [LinearOrder Γ'] [LinearOrder Γ'']

/-- Once a truncation reaches the ray, deleting the ray slope from its compressed lengths
recovers the finite prefix. The truncation length is measured from the anchor. -/
theorem erase_compress_truncate_lengths (d : TerminalRaySlopeData Γ) {n : ℕ}
    (hn : d.prefix.expand.length ≤ n) :
    (d.expand.truncate n).compress.lengths.erase d.raySlope = d.prefix.lengths := by
  ext m
  by_cases hm : m = d.raySlope
  · subst m
    rw [Finsupp.erase_same]
    exact Eq.symm <| Finsupp.notMem_support_iff.mp fun h => (d.lt_raySlope _ h).false
  rw [Finsupp.erase_ne hm]
  induction n, hn using Nat.le_induction with
  | base => rw [expand_truncate_length, FiniteCompressedSlopeData.compress_expand]
  | succ n hn ih =>
    rw [FiniteSlopeData.compress_lengths, InfiniteSlopeData.slopeMultiset_truncate_succ,
      d.expand_slope_of_le hn, Multiset.count_add]
    rw [FiniteSlopeData.compress_lengths] at ih
    simp only [ih, Multiset.count_singleton, ite_eq_right hm, add_zero]

variable [AddCommMonoid Γ] [AddCommMonoid Γ'] [AddCommMonoid Γ'']
  (d : TerminalRaySlopeData Γ) (f : Γ →+o Γ')

/-- Map the expanded slopes and normalize again so any segments identified with the
terminal ray are absorbed into it. -/
noncomputable def map : TerminalRaySlopeData Γ' :=
  (d.expand.map f).toTerminalRay (by
    have h : (d.expand.map f).slope = f ∘ d.expand.slope := funext (d.expand.map_slope f)
    rw [h]
    exact d.eventuallyConst_slope_expand.comp f)

/-- Normalizing the transported ray data preserves every mapped unit slope. -/
@[simp] theorem expand_map : (d.map f).expand = d.expand.map f :=
  InfiniteSlopeData.expand_toTerminalRay _ _

@[simp] theorem map_prefix_start : (d.map f).prefix.start = d.prefix.start := by
  rw [← expand_start, expand_map, InfiniteSlopeData.map_start, expand_start]

@[simp] theorem map_prefix_initialHeight :
    (d.map f).prefix.initialHeight = f d.prefix.initialHeight := by
  rw [← expand_initialHeight, expand_map, InfiniteSlopeData.map_initialHeight, expand_initialHeight]

/-- The slope of the terminal ray maps to the slope of the new terminal ray. -/
@[simp] theorem map_raySlope : (d.map f).raySlope = f d.raySlope := by
  rw [← (d.map f).expand_slope_of_le (le_max_left _ d.prefix.expand.length),
    expand_map, InfiniteSlopeData.map_slope, expand_slope_of_le _ (le_max_right _ _)]

/-- Transport can move the beginning of the ray earlier but never later. -/
theorem map_prefix_expand_length_le :
    (d.map f).prefix.expand.length ≤ d.prefix.expand.length := by
  by_contra! h
  have hlt := ((d.map f).expand_slope_lt_raySlope_iff _).mpr h
  rw [expand_map, InfiniteSlopeData.map_slope, d.expand_slope_of_le le_rfl, map_raySlope] at hlt
  exact hlt.false

/-- The new prefix collects lengths at equal image slopes, except that all contributions
at the image ray slope disappear into the ray. -/
@[simp] theorem map_prefix_lengths :
    (d.map f).prefix.lengths = (d.prefix.lengths.mapDomain f).erase (f d.raySlope) := by
  -- Truncate at the old join, which still lies on the new ray.
  rw [← (d.map f).erase_compress_truncate_lengths (d.map_prefix_expand_length_le f)]
  simp

/-- The mapped prefix is exactly the transport of the old prefix if and only if no
supported prefix slope acquires the image ray slope. -/
theorem map_prefix_eq_iff :
    (d.map f).prefix = d.prefix.map f ↔
      ∀ m ∈ d.prefix.lengths.support, f m ≠ f d.raySlope := by
  rw [FiniteCompressedSlopeData.ext_iff]
  simp only [map_prefix_start, FiniteCompressedSlopeData.map_start, map_prefix_initialHeight,
    FiniteCompressedSlopeData.map_initialHeight, true_and, map_prefix_lengths,
    FiniteCompressedSlopeData.map_lengths]
  have h : f d.raySlope ∉ (d.prefix.lengths.mapDomain f).support ↔
      ∀ m ∈ d.prefix.lengths.support, f m ≠ f d.raySlope := by
    simp [Finsupp.mapDomain_support_of_subsingletonAddUnits]
  rw [← h, Finsupp.notMem_support_iff]
  constructor
  · intro he
    exact (congrArg (fun l => l (f d.raySlope)) he).symm.trans Finsupp.erase_same
  · intro he
    rw [Finsupp.erase_eq_update_zero, ← he, Finsupp.update_self]

/-- A strictly monotone map preserves the whole finite prefix. -/
theorem map_prefix_of_strictMono (hf : StrictMono f) :
    (d.map f).prefix = d.prefix.map f :=
  (d.map_prefix_eq_iff f).mpr fun m hm => (hf (d.lt_raySlope m hm)).ne

/-- Transport acts pointwise on the whole half-line of heights and preserves the initial
infinite heights. -/
@[simp] theorem heights_map (n : ℕ) :
    (d.map f).heights n = WithTop.map f (d.heights n) := by
  rw [heights_def, expand_map, InfiniteSlopeData.heights_map, heights_def]

@[simp] theorem map_id : d.map (OrderAddMonoidHom.id Γ) = d := by
  apply expand_injective
  ext <;> simp

@[simp] theorem map_map (g : Γ' →+o Γ'') : (d.map f).map g = d.map (g.comp f) := by
  apply expand_injective
  ext <;> simp

/-- The terminal ray of the real polygon starts exactly at the end of the prefix. -/
theorem isTerminalRay_heights (r : TerminalRaySlopeData ℝ) :
    IsTerminalRay r.heights (r.prefix.start + r.prefix.expand.length) r.raySlope := by
  rw [isTerminalRay_iff]
  constructor
  · refine eqAffineFrom_iff_finite_and_unitSlope_eq.mpr ⟨fun n hn =>
      r.heights_ne_top_iff.mpr (by omega), fun n hn => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show r.prefix.start ≤ n by omega)
    rw [unitSlope_heights, expand_slope_of_le _ (by omega)]
  · intro p hp
    obtain ⟨hfin, hs⟩ := eqAffineFrom_iff_finite_and_unitSlope_eq.mp hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (r.heights_ne_top_iff.mp (hfin p le_rfl))
    have hi := hs _ le_rfl
    rw [unitSlope_heights] at hi
    exact Nat.add_le_add_left (le_of_not_gt fun h =>
      ((r.expand_slope_lt_raySlope_iff i).mpr h).ne hi) _

/-- A real realization preserves the first index of the ray exactly when no finite
segment maps to its slope. In particular the rational cast preserves this index. -/
theorem isTerminalRay_map_heights_iff (g : Γ →+o ℝ) :
    IsTerminalRay (fun n => WithTop.map g (d.heights n))
      (d.prefix.start + d.prefix.expand.length) (g d.raySlope) ↔
      ∀ m ∈ d.prefix.lengths.support, g m ≠ g d.raySlope := by
  rw [← funext (d.heights_map g)]
  have hr := (d.map g).isTerminalRay_heights
  rw [map_prefix_start, map_raySlope] at hr
  constructor
  · intro h m hm
    have hlen := Nat.add_left_cancel (h.unique hr).1
    rw [← Finsupp.mem_toMultiset, ← d.prefix.slopeMultiset_expand] at hm
    obtain ⟨i, rfl⟩ := FiniteSlopeData.mem_slopeMultiset.mp hm
    have hi := ((d.map g).expand_slope_lt_raySlope_iff i).mpr (hlen ▸ i.isLt)
    rw [expand_map, InfiniteSlopeData.map_slope, d.expand_slope_of_lt i.isLt,
      map_raySlope] at hi
    exact hi.ne
  · intro h
    rwa [(d.map_prefix_eq_iff g).mpr h, FiniteCompressedSlopeData.expand_map,
      FiniteSlopeData.map_length] at hr

end TerminalRaySlopeData

end TauCeti
