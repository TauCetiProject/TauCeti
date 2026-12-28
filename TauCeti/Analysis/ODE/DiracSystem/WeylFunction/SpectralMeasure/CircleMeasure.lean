/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.CircleMeasure
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.Holomorphic

/-!
# The circle measures of the spectral measures of a Dirac system

Let `q` be locally integrable on `[0, ∞)`, let `m` be its Weyl function, let `μ` be its Neumann
spectral measure, and let `β ≥ 0` be the coefficient in `Im m(z) = β Im z + P[μ](z)`. The finite
measure `ν = C_*(dμ / (π (1 + x²))) + β δ₁` on the circle, `C` being the boundary Cayley map,
represents `m` as a Herglotz transform, `m(z) = Re m(i) + i H_ν((z - i) / (z + i))`, and its total
mass is `Im m(i)`. The same holds for the Dirichlet spectral measure and `-1 / m`.

The coefficients `β` exist by `TauCeti.exists_im_diracWeylFunction_eq` and
`TauCeti.exists_im_neg_inv_diracWeylFunction_eq`.

## Main results

* `TauCeti.diracWeylFunction_eq_re_add_I_mul_herglotzTransform`,
  `TauCeti.neg_inv_diracWeylFunction_eq_re_add_I_mul_herglotzTransform`: `m` and `-1 / m` as
  Herglotz transforms.
* `TauCeti.coe_mass_toCircle_diracSpectralMeasure`,
  `TauCeti.coe_mass_toCircle_diracDirichletSpectralMeasure`: the total masses are `Im m(i)` and
  `Im(-1 / m(i))`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public section

open Complex MeasureTheory Set
open scoped NNReal
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ}

/-- The Weyl function is the Herglotz transform of the circle measure of the Neumann spectral
measure: `m(z) = Re m(i) + i H((z - i) / (z + i))`, for `β` the mass at infinity of `Im m`. -/
theorem diracWeylFunction_eq_re_add_I_mul_herglotzTransform (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (diracWeylFunction q z).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z)
    {z : ℂ} (hz : 0 < z.im) :
    diracWeylFunction q z = (diracWeylFunction q I).re +
      I * ((isPoissonFinite_diracSpectralMeasure hq).toCircle β : Measure Circle).herglotzTransform
        ((z - I) / (z + I)) :=
  (isPoissonFinite_diracSpectralMeasure hq).eq_re_add_I_mul_herglotzTransform_toCircle
    (differentiableOn_diracWeylFunction hq) hβ hz

/-- The function `-1 / m` is the Herglotz transform of the circle measure of the Dirichlet spectral
measure: `-1 / m(z) = Re(-1 / m(i)) + i H((z - i) / (z + i))`, for `β` the mass at infinity of
`Im(-1 / m)`. -/
theorem neg_inv_diracWeylFunction_eq_re_add_I_mul_herglotzTransform
    (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (-(diracWeylFunction q z)⁻¹).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracDirichletSpectralMeasure q) z)
    {z : ℂ} (hz : 0 < z.im) :
    -(diracWeylFunction q z)⁻¹ = (-(diracWeylFunction q I)⁻¹).re +
      I * ((isPoissonFinite_diracDirichletSpectralMeasure hq).toCircle β :
        Measure Circle).herglotzTransform ((z - I) / (z + I)) :=
  (isPoissonFinite_diracDirichletSpectralMeasure hq).eq_re_add_I_mul_herglotzTransform_toCircle
    (differentiableOn_neg_inv_diracWeylFunction hq) hβ hz

/-- The total mass of the circle measure of the Neumann spectral measure is `Im m(i)`. -/
theorem coe_mass_toCircle_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (diracWeylFunction q z).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z) :
    (((isPoissonFinite_diracSpectralMeasure hq).toCircle β).mass : ℝ) =
      (diracWeylFunction q I).im := by
  rw [IsPoissonFinite.coe_mass_toCircle, hβ I (by simp), I_im, mul_one]

/-- The total mass of the circle measure of the Dirichlet spectral measure is `Im(-1 / m(i))`. -/
theorem coe_mass_toCircle_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (-(diracWeylFunction q z)⁻¹).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracDirichletSpectralMeasure q) z) :
    (((isPoissonFinite_diracDirichletSpectralMeasure hq).toCircle β).mass : ℝ) =
      (-(diracWeylFunction q I)⁻¹).im := by
  rw [IsPoissonFinite.coe_mass_toCircle, hβ I (by simp), I_im, mul_one]

end TauCeti
