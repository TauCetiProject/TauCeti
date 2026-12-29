/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The filters at infinity of closed half-planes and sectors

The filter `cocompact ℂ ⊓ 𝓟 {s | a ≤ s.re}` describes `|s| → ∞` within the closed half-plane
`a ≤ Re s`. Translations map such filters to each other
(`Complex.tendsto_sub_cocompact_inf_principal_le_re`), so a limit at infinity in one closed
half-plane gives limits in its translates.

Likewise `cocompact ℂ ⊓ 𝓟 {s | δ * ‖s - z₀‖ ≤ (s - z₀).re}` describes `|s| → ∞` within a closed
sector with vertex `z₀`. Far from the origin, this sector lies in every wider sector
`δ' * ‖s - s₀‖ ≤ (s - s₀).re`, `δ' < δ`, whatever its vertex `s₀`
(`Complex.eventually_mul_norm_sub_le_re_sub`), so for limits at infinity in sectors the vertex can
be moved at the cost of an arbitrarily small change of `δ`.
-/

public section

open Filter

namespace Complex

/-- The translation `s ↦ s - s₀` maps the filter at infinity of the closed half-plane
`a + Re s₀ ≤ Re s` to that of the closed half-plane `a ≤ Re z`. -/
theorem tendsto_sub_cocompact_inf_principal_le_re (a : ℝ) (s₀ : ℂ) :
    Tendsto (fun s : ℂ ↦ s - s₀) (cocompact ℂ ⊓ 𝓟 {s : ℂ | a + s₀.re ≤ s.re})
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | a ≤ z.re}) :=
  (Homeomorph.subRight s₀).isClosedEmbedding.tendsto_cocompact.inf
    (tendsto_principal_principal.mpr fun s (hs : a + s₀.re ≤ s.re) ↦ by
      simpa [le_sub_iff_add_le] using hs)

/-- Far from the origin, the sector `δ |s - z₀| ≤ Re (s - z₀)` lies in the sector
`δ' |s - s₀| ≤ Re (s - s₀)` for every `δ' < δ` and every vertex `s₀`. -/
theorem eventually_mul_norm_sub_le_re_sub (z₀ s₀ : ℂ) {δ δ' : ℝ} (hδ : δ' < δ) :
    ∀ᶠ s in cocompact ℂ ⊓ 𝓟 {s : ℂ | δ * ‖s - z₀‖ ≤ (s - z₀).re},
      δ' * ‖s - s₀‖ ≤ (s - s₀).re := by
  refine eventually_inf_principal.mpr ?_
  filter_upwards [((tendsto_dist_right_cocompact_atTop s₀).const_mul_atTop
    (sub_pos.mpr hδ)).eventually_ge_atTop ((|δ| + 1) * ‖z₀ - s₀‖)]
    with s hs (hmem : δ * ‖s - z₀‖ ≤ (s - z₀).re)
  rw [dist_eq_norm] at hs
  have hnorm : |‖s - s₀‖ - ‖s - z₀‖| ≤ ‖z₀ - s₀‖ := by
    simpa using abs_norm_sub_norm_le (s - s₀) (s - z₀)
  have hmul : δ * (‖s - s₀‖ - ‖s - z₀‖) ≤ |δ| * ‖z₀ - s₀‖ :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr))
  have hre : -‖z₀ - s₀‖ ≤ (z₀ - s₀).re := neg_le_of_abs_le (abs_re_le_norm _)
  have hsum : (s - s₀).re = (s - z₀).re + (z₀ - s₀).re := by simp
  linarith

end Complex
