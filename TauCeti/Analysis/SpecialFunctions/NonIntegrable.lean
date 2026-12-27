/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Non-integrability of `x⁻¹` at `0⁺`

The function `x⁻¹` is not integrable near `0` on the right
(`TauCeti.not_integrableAtFilter_inv_nhdsGT_zero`).
-/

public section

namespace TauCeti

open Filter MeasureTheory Set
open scoped Topology

/-- The function `x⁻¹` is not integrable near `0` on the right. -/
theorem not_integrableAtFilter_inv_nhdsGT_zero :
    ¬ IntegrableAtFilter (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) := by
  rintro ⟨s, hs, hi⟩
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hs
  have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Ioi.1 hb).le).2 (hi.mono_set hbs)
  simp [(mem_Ioi.1 hb).ne] at this

end TauCeti
