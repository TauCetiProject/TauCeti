/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations

/-!
# Sup-inf bounds for infimal composition in `ℝ≥0∞`

For kernels `f : α → β → ℝ≥0∞` and `g : β → γ → ℝ≥0∞`, `ENNReal.max_iSup_iInf_comp_le`
bounds the maximum of the two directed sup-inf quantities `⨆ x, ⨅ z, h x z` and
`⨆ z, ⨅ x, h x z` of their infimal composition `h x z = ⨅ y, f x y + g y z` by the sum of the
same maxima for `f` and for `g`.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, Lemma 4.2 and the Hausdorff part of its proof, p. 7.
-/

public section

namespace ENNReal

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The maximum of the two directed sup-inf quantities of the infimal composition
`x, z ↦ ⨅ y, f x y + g y z` is at most the sum of the same maxima for `f` and for `g`.
It generalizes, to arbitrary kernels, the Hausdorff part of the proof of
Abraham–Delmas–Hoscheit, Lemma 4.2 (arXiv:1202.5464v1, p. 7). -/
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
