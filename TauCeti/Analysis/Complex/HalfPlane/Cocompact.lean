/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.RCLike

/-!
# The filters at infinity of closed half-planes and sectors

The filter `cocompact ℂ ⊓ 𝓟 {s | a ≤ s.re}` describes `|s| → ∞` within the closed half-plane
`a ≤ Re s`. Translations map such filters to each other
(`Complex.tendsto_sub_const_cocompact_inf_principal_le_re`), so a limit at infinity in one
closed half-plane gives limits in its translates.

The filter `cocompact ℂ ⊓ 𝓟 {s | δ * ‖s‖ ≤ s.re}` describes `|s| → ∞` within a closed sector about
the positive real axis. For `δ ≤ 1` the sector contains that axis, so a limit at infinity in the
sector gives the limit along the reals (`Complex.tendsto_ofReal_atTop_cocompact_inf_sector`). For
`0 < δ` the real part tends to `+∞` along this filter (`Complex.tendsto_re_cocompact_inf_sector`).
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

/-- For `δ ≤ 1`, the positive real axis tends to infinity within the closed sector
`δ |s| ≤ Re s`. -/
theorem tendsto_ofReal_atTop_cocompact_inf_sector {δ : ℝ} (hδ : δ ≤ 1) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) atTop (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) := by
  rw [← Metric.cobounded_eq_cocompact]
  refine tendsto_inf.mpr ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ, tendsto_principal.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  simpa [abs_of_nonneg hx] using mul_le_of_le_one_left hx hδ

/-- For `0 < δ`, the real part tends to `+∞` as `s → ∞` in the closed sector `δ |s| ≤ Re s`. -/
theorem tendsto_re_cocompact_inf_sector {δ : ℝ} (hδ : 0 < δ) :
    Tendsto re (cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s‖ ≤ s.re}) atTop :=
  tendsto_atTop_mono' _ (mem_inf_of_right (mem_principal_self _))
    ((tendsto_norm_cocompact_atTop.mono_left inf_le_left).const_mul_atTop hδ)

end Complex
