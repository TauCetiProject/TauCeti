/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Truncation

/-!
# Checks for the circle measures of the spectral measures: the free case

For the zero potential `m = i` and the Neumann spectral measure is Lebesgue measure, also for every
truncation. The circle measure of `(0, dx)` has total mass `1 = Im m(i)`, and its Herglotz transform
is constantly `1`, so that `m = Re m(i) + i H = i`.
-/

public section

open Complex MeasureTheory Set
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti.Examples.SpectralMeasureTruncation

/-- For the zero potential, `Im m = 1 = 0 · Im z + P[dx]`: the mass at infinity is `β = 0`. -/
theorem im_diracWeylFunction_zero_potential {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (diracWeylFunction 0 z).im =
      ((0 : NNReal) : ℝ) * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure 0) z := by
  rw [diracWeylFunction_zero_potential hz, diracSpectralMeasure_zero_potential,
    upperHalfPlanePoissonIntegral_volume hz]
  simp

/-- For the zero potential the circle measure of the spectral measure has total mass
`1 = Im i = Im m(i)`. -/
theorem coe_mass_toCircle_zero_potential :
    (((isPoissonFinite_diracSpectralMeasure (q := 0) locallyIntegrableOn_zero).toCircle 0).mass
      : ℝ) = 1 := by
  rw [coe_mass_toCircle_diracSpectralMeasure (q := 0) locallyIntegrableOn_zero
    fun _ ↦ im_diracWeylFunction_zero_potential, diracWeylFunction_zero_potential (by simp), I_im]

/-- For the zero potential the Herglotz transform of the circle measure is constantly `1`. -/
theorem herglotzTransform_toCircle_zero_potential {z : ℂ} (hz : 0 < z.im) :
    ((isPoissonFinite_diracSpectralMeasure (q := 0) locallyIntegrableOn_zero).toCircle 0 :
      Measure Circle).herglotzTransform ((z - I) / (z + I)) = 1 := by
  have h := diracWeylFunction_eq_re_add_I_mul_herglotzTransform (q := 0)
    locallyIntegrableOn_zero
    (fun _ ↦ im_diracWeylFunction_zero_potential) hz
  rw [diracWeylFunction_zero_potential hz, diracWeylFunction_zero_potential (by simp), I_re,
    ofReal_zero, zero_add] at h
  exact (mul_left_cancel₀ I_ne_zero (h.symm.trans (mul_one I).symm))

end TauCeti.Examples.SpectralMeasureTruncation
