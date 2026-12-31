/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Normed.Group.LocallyBounded

/-!
# Local boundedness of norm-bounded families in Hardy spaces of the upper half-plane

For `0 < p < ∞`, a family in `H^p(ℂ₊)` with uniformly bounded norms is locally bounded on `ℂ₊`
(`TauCeti.isLocallyBoundedOn_of_upperHalfPlaneHardyNorm_le`). This follows from the point bound
`|F(z)|^p ≤ 2 ‖F‖_p^p / (π Im z)` (`TauCeti.MemUpperHalfPlaneHardy.rpow_norm_le`), since `Im z`
is bounded below by a positive constant on each compact subset of `ℂ₊`.
-/

public section

open Complex Set
open scoped ENNReal Real
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {p : ℝ≥0∞}

/-- For `0 < p < ∞`, a norm-bounded family in `H^p(ℂ₊)` is locally bounded on `ℂ₊`. -/
theorem isLocallyBoundedOn_of_upperHalfPlaneHardyNorm_le {ι : Type*} {F : ι → ℂ → ℂ} (hp : p ≠ 0)
    (hp_top : p ≠ ∞) (hF : ∀ i, MemUpperHalfPlaneHardy p (F i)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hle : ∀ i, upperHalfPlaneHardyNorm p (F i) ≤ C) : IsLocallyBoundedOn F upperHalfPlaneSet := by
  refine isLocallyBoundedOn_def.2 fun K hK hKc ↦ ?_
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ z.im := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn hne continuous_im.continuousOn
      exact ⟨z.im, hK hz, fun w hw ↦ hmin hw⟩
  refine ⟨(2 * C.toReal ^ p.toReal / (π * δ)) ^ p.toReal⁻¹, fun i z hz ↦ ?_⟩
  have hz0 : 0 < z.im := hK hz
  have hb := MemUpperHalfPlaneHardy.rpow_norm_le (p := p.toReal) hr
    (by rw [ENNReal.ofReal_toReal hp_top]; exact hF i) hz0
  rw [ENNReal.ofReal_toReal hp_top] at hb
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr,
    Real.rpow_inv_rpow (by positivity) hr.ne']
  refine hb.trans ?_
  have h1 := ENNReal.toReal_mono hC (hle i)
  have h2 := hδK z hz
  gcongr

end TauCeti
