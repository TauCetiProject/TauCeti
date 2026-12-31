/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.LocalProduct
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided.Shift
public import TauCeti.Dynamics.SymbolicDynamics.Shift
public import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift
import TauCeti.Dynamics.LocalProduct.FullShift

/-!
# Two-sided one-step subshifts of finite type have hyperbolic local product structure

For a discrete alphabet `α` (possibly infinite) and any transition relation `A : α → α → Bool`,
endow the two-sided one-step subshift of finite type `TauCeti.sftTwoSided A` with the subtype
metric induced by `SymbolicDynamics.FullShift.twoSidedMetricSpace`. The local stable and unstable
sets of `TauCeti.sftTwoSidedShiftHomeomorph A` are the traces of those of the full shift
`SymbolicDynamics.FullShift.shiftHomeomorph 1`.

When `x` and `z` lie in `sftTwoSided A` and agree at `0`, the bracket sequence `y` equal to `z`
on the nonpositive coordinates and to `x` on the nonnegative coordinates satisfies the one-step
transition condition `A (y k) (y (k + 1))` at every `k : ℤ`, so `y ∈ sftTwoSided A`. Together
with the contraction bounds inherited from the full shift, this shows that every two-sided
one-step subshift of finite type has hyperbolic local product structure.

## Main results

* `TauCeti.mem_localStableSet_sftTwoSidedShiftHomeomorph_iff` and
  `TauCeti.mem_localUnstableSet_sftTwoSidedShiftHomeomorph_iff`: the local stable and unstable sets
  are the restrictions of those of the full shift.
* `TauCeti.hasHyperbolicLocalProductStructure_sftTwoSidedShiftHomeomorph`: every two-sided
  one-step subshift of finite type has hyperbolic local product structure.
-/

public section

open Function Set SymbolicDynamics.FullShift

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

attribute [local instance] twoSidedMetricSpace

/-- The local stable sets of `sftTwoSidedShiftHomeomorph A` are the intersections of the local
stable sets of the full shift with `sftTwoSided A`. -/
theorem mem_localStableSet_sftTwoSidedShiftHomeomorph_iff {A : α → α → Bool}
    {x y : sftTwoSided A} {δ : ℝ} :
    y ∈ localStableSet (sftTwoSidedShiftHomeomorph A) x δ ↔
      y.val ∈ localStableSet (shiftHomeomorph (A := α) (1 : ℤ)) x.val δ := by
  rw [coe_sftTwoSidedShiftHomeomorph, coe_shiftHomeomorph,
    ← (semiconj_val_sftTwoSidedShift (A := A)).preimage_localStableSet isometry_subtypeVal x δ,
    mem_preimage]

/-- The local unstable sets of `sftTwoSidedShiftHomeomorph A` are the intersections of the local
unstable sets of the full shift with `sftTwoSided A`. -/
theorem mem_localUnstableSet_sftTwoSidedShiftHomeomorph_iff {A : α → α → Bool}
    {x y : sftTwoSided A} {δ : ℝ} :
    y ∈ (sftTwoSidedShiftHomeomorph A).localUnstableSet x δ ↔
      y.val ∈ (shiftHomeomorph (A := α) (1 : ℤ)).localUnstableSet x.val δ := by
  rw [← Homeomorph.localStableSet_symm, ← Homeomorph.localStableSet_symm,
    coe_sftTwoSidedShiftHomeomorph_symm, shiftHomeomorph_symm, coe_shiftHomeomorph,
    ← (semiconj_val_sftTwoSidedShift_symm (A := A)).preimage_localStableSet
      isometry_subtypeVal x δ, mem_preimage]

/-- **Every two-sided one-step subshift of finite type has hyperbolic local product structure**,
for the subtype metric induced by `SymbolicDynamics.FullShift.twoSidedMetricSpace`. -/
theorem hasHyperbolicLocalProductStructure_sftTwoSidedShiftHomeomorph (A : α → α → Bool) :
    (sftTwoSidedShiftHomeomorph A).HasHyperbolicLocalProductStructure where
  inter_nonempty δ hδ := by
    obtain ⟨ε, hεpos, hε⟩ :=
      (hasHyperbolicLocalProductStructure_shiftHomeomorph (A := α)).inter_nonempty
        (min δ (1 / 2)) (lt_min hδ (by norm_num))
    refine ⟨ε, hεpos, fun x z hxz ↦ ?_⟩
    obtain ⟨y, hys, hyu⟩ := hε hxz
    have hys0 : ∀ i : ℤ, 0 ≤ i → x.val i = y i := by
      have h : y ∈ localStableSet (shiftHomeomorph (A := α) (1 : ℤ)) x.val ((1 / 2) ^ (0 + 1)) :=
        localStableSet_mono ((min_le_right δ (1 / 2)).trans_eq (by norm_num)) hys
      simpa using (mem_localStableSet_shiftHomeomorph_iff (n := 0)).1 h
    have hyu0 : ∀ i : ℤ, i ≤ 0 → z.val i = y i := by
      have h : y ∈ (shiftHomeomorph (A := α) (1 : ℤ)).localUnstableSet z.val
          ((1 / 2) ^ (0 + 1)) :=
        Homeomorph.localUnstableSet_mono ((min_le_right δ (1 / 2)).trans_eq (by norm_num)) hyu
      simpa using (mem_localUnstableSet_shiftHomeomorph_iff (n := 0)).1 h
    have hymem : y ∈ sftTwoSided A := mem_sftTwoSided.2 fun k ↦ by
      rcases le_or_gt 0 k with hk | hk
      · rw [← hys0 k hk, ← hys0 (k + 1) (by omega)]
        exact mem_sftTwoSided.1 x.property k
      · rw [← hyu0 k hk.le, ← hyu0 (k + 1) (by omega)]
        exact mem_sftTwoSided.1 z.property k
    refine ⟨⟨y, hymem⟩,
      mem_localStableSet_sftTwoSidedShiftHomeomorph_iff.2
        (localStableSet_mono (min_le_left _ _) hys),
      mem_localUnstableSet_sftTwoSidedShiftHomeomorph_iff.2
        (Homeomorph.localUnstableSet_mono (min_le_left _ _) hyu)⟩
  contraction := by
    obtain ⟨δ, hδ, r, hr, c, hc, hs, hu⟩ :=
      (hasHyperbolicLocalProductStructure_shiftHomeomorph (A := α)).contraction
    refine ⟨δ, hδ, r, hr, c, hc, fun x y h n ↦ ?_, fun x y h n ↦ ?_⟩
    · simpa only [Subtype.dist_eq, coe_sftTwoSidedShiftHomeomorph, coe_shiftHomeomorph,
        ((semiconj_val_sftTwoSidedShift (A := A)).iterate_right n).eq] using
        hs (x := x.val) (y := y.val) (mem_localStableSet_sftTwoSidedShiftHomeomorph_iff.1 h) n
    · simpa only [Subtype.dist_eq, coe_sftTwoSidedShiftHomeomorph_symm, shiftHomeomorph_symm,
        coe_shiftHomeomorph,
        ((semiconj_val_sftTwoSidedShift_symm (A := A)).iterate_right n).eq] using
        hu (x := x.val) (y := y.val) (mem_localUnstableSet_sftTwoSidedShiftHomeomorph_iff.1 h) n

end TauCeti
