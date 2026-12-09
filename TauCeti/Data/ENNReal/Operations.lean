/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations

/-!
# Bounds by sums of infima in `ℝ≥0∞`

This file contains inequalities for extended nonnegative real kernels. In particular,
`ENNReal.max_iSup_iInf_comp_le` bounds the two directed cross-infima of the infimal composition
of two kernels by the sum of the corresponding quantities for the individual kernels.
-/

public section

namespace ENNReal

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The two directed cross-infima of the infimal composition of `f` and `g` are bounded by the
sum of the corresponding maxima of suprema of infima for `f` and `g`. -/
theorem max_iSup_iInf_comp_le {f : α → β → ℝ≥0∞} {g : β → γ → ℝ≥0∞} :
    max (⨆ x, ⨅ z, ⨅ y, f x y + g y z) (⨆ z, ⨅ x, ⨅ y, f x y + g y z) ≤
      max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) +
        max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) := by
  refine max_le (iSup_le fun x ↦ ?_) (iSup_le fun z ↦ ?_)
  · calc
      ⨅ z, ⨅ y, f x y + g y z = ⨅ y, ⨅ z, f x y + g y z := iInf_comm
      _ = ⨅ y, f x y + ⨅ z, g y z := by simp only [ENNReal.add_iInf]
      _ ≤ ⨅ y, f x y + max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) := by
        gcongr with y
        exact (le_iSup (fun y ↦ ⨅ z, g y z) y).trans (le_max_left _ _)
      _ = (⨅ y, f x y) + max (⨆ y, ⨅ z, g y z) (⨆ z, ⨅ y, g y z) :=
        ENNReal.iInf_add.symm
      _ ≤ _ := add_le_add_left ((le_iSup (fun x ↦ ⨅ y, f x y) x).trans (le_max_left _ _)) _
  · calc
      ⨅ x, ⨅ y, f x y + g y z = ⨅ y, ⨅ x, f x y + g y z := iInf_comm
      _ = ⨅ y, (⨅ x, f x y) + g y z := by simp only [ENNReal.iInf_add]
      _ ≤ ⨅ y, max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) + g y z := by
        gcongr with y
        exact (le_iSup (fun y ↦ ⨅ x, f x y) y).trans (le_max_right _ _)
      _ = max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) + ⨅ y, g y z :=
        ENNReal.add_iInf.symm
      _ ≤ _ := add_le_add_right ((le_iSup (fun z ↦ ⨅ y, g y z) z).trans (le_max_right _ _)) _

end ENNReal
