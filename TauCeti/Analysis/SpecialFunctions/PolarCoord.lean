/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Polar coordinates on `ℝ × ℝ`

Coordinate-region characterizations for Mathlib's `polarCoord` chart on `ℝ × ℝ`.

## Main results

* `TauCeti.polarCoord_symm_mem_firstQuadrant_iff`: on the slit-plane target of `polarCoord`,
  `polarCoord.symm (r, ψ)` lies in the open first quadrant `(0, ∞) × (0, ∞)` exactly when
  `ψ ∈ (0, π / 2)`.
-/

public section

open Set

namespace TauCeti

/-- On `polarCoord.target`, `polarCoord.symm (r, ψ)` lies in the open first quadrant
`(0, ∞) × (0, ∞)` if and only if `ψ ∈ (0, π / 2)`. -/
theorem polarCoord_symm_mem_firstQuadrant_iff {r ψ : ℝ} (hr : 0 < r)
    (hψ : ψ ∈ Ioo (-Real.pi) Real.pi) :
    polarCoord.symm (r, ψ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔ ψ ∈ Ioo 0 (Real.pi / 2) := by
  simp only [polarCoord_symm_apply, mem_prod, mem_Ioi, mem_Ioo, mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨hcos, hsin⟩
    have hψ_pos : 0 < ψ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp at hsin
      · exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt hlt hψ.1) (not_lt.mpr hsin.le)
    refine ⟨hψ_pos, ?_⟩
    by_contra hge
    push Not at hge
    have hle0 : Real.cos ψ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos, hψ.2])
    exact absurd hcos (not_lt.mpr hle0)
  · rintro ⟨h1, h2⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h1], h2⟩,
      Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos, h2])⟩

end TauCeti
