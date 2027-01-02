/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic

/-!
# Suprema of real numbers in the extended reals

A supremum of real numbers can be formed in `ℝ≥0∞`, after truncation of the terms at `0`, or in
`EReal`, without truncation. The two agree when the latter is nonnegative. This is the translation
between variational formulas for `ℝ≥0∞`-valued functionals, such as relative entropy, and Legendre
transforms, which have values in `EReal`.

## Main results

* `EReal.coe_iSup_ofReal`: a nonnegative supremum of reals is not changed by truncation at `0`.
-/

public section

open scoped ENNReal

namespace EReal

/-- If the supremum in `EReal` of the real numbers `f i` is nonnegative, then it equals the supremum
in `ℝ≥0∞` of the truncations `ENNReal.ofReal (f i)`. -/
theorem coe_iSup_ofReal {ι : Sort*} {f : ι → ℝ} (h : 0 ≤ ⨆ i, (f i : EReal)) :
    ((⨆ i, ENNReal.ofReal (f i) : ℝ≥0∞) : EReal) = ⨆ i, (f i : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rw [← coe_toENNReal h, coe_ennreal_le_coe_ennreal_iff]
    refine iSup_le fun i ↦ ?_
    rw [← real_coe_toENNReal]
    exact toENNReal_le_toENNReal (le_iSup (fun i ↦ (f i : EReal)) i)
  · calc (f i : EReal) ≤ (ENNReal.ofReal (f i) : EReal) := by
          rw [coe_ennreal_ofReal]
          exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
      _ ≤ _ := coe_ennreal_le_coe_ennreal_iff.2 (le_iSup (fun i ↦ ENNReal.ofReal (f i)) i)

end EReal
