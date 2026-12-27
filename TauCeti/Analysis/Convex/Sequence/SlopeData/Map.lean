/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.SlopeData.TerminalRay

/-!
# Changing the value monoid of terminal-ray slope data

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

namespace TerminalRaySlopeData

variable [LinearOrder Γ] [LinearOrder Γ'] [LinearOrder Γ'']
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
  rw [← h]
  constructor
  · intro he
    apply Finsupp.notMem_support_iff.mpr
    exact (congrArg (fun l => l (f d.raySlope)) he).symm.trans Finsupp.erase_same
  · exact Finsupp.erase_of_notMem_support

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
