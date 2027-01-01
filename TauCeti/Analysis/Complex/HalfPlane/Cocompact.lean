/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The filters at infinity of closed half-planes

The filter `cocompact ℂ ⊓ 𝓟 {s | a ≤ s.re}` describes `|s| → ∞` within the closed half-plane
`a ≤ Re s`. Translations map such filters to each other
(`Complex.tendsto_sub_const_cocompact_inf_principal_le_re`), so a limit at infinity in one
closed half-plane gives limits in its translates.
-/

public section

open Filter

namespace Complex

/-- The translation `s ↦ s - s₀` maps the filter at infinity of the closed half-plane
`a + Re s₀ ≤ Re s` to that of the closed half-plane `a ≤ Re z`. -/
theorem tendsto_sub_const_cocompact_inf_principal_le_re (a : ℝ) (s₀ : ℂ) :
    Tendsto (fun s : ℂ ↦ s - s₀) (cocompact ℂ ⊓ 𝓟 {s : ℂ | a + s₀.re ≤ s.re})
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | a ≤ z.re}) :=
  (Homeomorph.subRight s₀).isClosedEmbedding.tendsto_cocompact.inf
    (tendsto_principal_principal.mpr fun s (hs : a + s₀.re ≤ s.re) ↦ by
      simpa [le_sub_iff_add_le] using hs)

end Complex
