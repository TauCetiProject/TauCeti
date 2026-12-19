/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Smul
public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Morse–Bott pseudo-gradients of a positive multiple of a function

If `X` is a pseudo-gradient adapted to `f` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`), then the same field is adapted to `c • f` for every
constant `c > 0` (`TauCeti.IsBottAdaptedPseudoGradient.smul`): the differential of `c • f` is `c`
times that of `f`, so the two functions have the same critical points and `c • f` decreases along
`X` wherever `f` does, and near a critical point `X` is linear in the rescaled Morse–Bott chart
`TauCeti.MorseBottChart.smul` of `c • f`.

For instance, a pseudo-gradient adapted to the height `cos θ` of a circle is adapted to `ε cos θ`.
The negative gradient of `ε cos θ` for `ε` times a metric is the negative gradient of `cos θ` for
that metric, so the standard metric of `ε cos θ` near its critical points is `ε` times the standard
metric of `cos θ`.

## Main declarations

* `TauCeti.IsBottAdaptedPseudoGradient.smul`: a pseudo-gradient adapted to `f` is adapted to
  `c • f` for `c > 0`.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {c : ℝ}

namespace IsBottAdaptedPseudoGradient

/-- **Rescaling the function.** If `X` is adapted to `f` in the Morse–Bott sense, then it is adapted
to `c • f` for every constant `c > 0`. -/
theorem smul (hX : IsBottAdaptedPseudoGradient f X) (hc : 0 < c) :
    IsBottAdaptedPseudoGradient (c • f) X where
  contMDiff := hX.contMDiff
  mvfderiv_apply_lt_zero y hy := by
    have hy' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0 := by
      rwa [Ne, ← mvfderiv_eq_zero_iff, mvfderiv_const_smul_field, smul_eq_zero,
        or_iff_right hc.ne', mvfderiv_eq_zero_iff] at hy
    rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (hX.mvfderiv_apply_lt_zero y hy')
  exists_morseBottChart y hy := by
    have hy' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 := by
      rwa [← mvfderiv_eq_zero_iff, mvfderiv_const_smul_field, smul_eq_zero, or_iff_right hc.ne',
        mvfderiv_eq_zero_iff] at hy
    obtain ⟨φ, hφ⟩ := hX.exists_morseBottChart y hy'
    exact ⟨φ.smul hc, φ.coord_mfderiv_smul hc hφ⟩

end IsBottAdaptedPseudoGradient

end TauCeti
