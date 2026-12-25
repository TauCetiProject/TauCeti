/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.CircleMeasure
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.CompactSupport
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.CompactSupport

/-!
# Weak convergence of the spectral measures of truncated potentials

Let `q` be locally integrable on `[0, ∞)` and let `μ_T` be the Neumann spectral measure of the
potential `q` cut off to `[0, T]`, which is `dx / |E(T, x)|²`. As `T → ∞`, the finite measures
`C_*(dμ_T / (π (1 + x²)))` on the circle, `C` being the boundary Cayley map, converge weakly to
`C_*(dμ / (π (1 + x²))) + β δ₁`, where `μ` is the Neumann spectral measure of `q` and `β ≥ 0` is the
coefficient in `Im m(z) = β Im z + P[μ](z)`. The same holds for the Dirichlet spectral measures.

The Weyl function of the truncated potential is the Weyl approximant `-E~(T, ·) / E(T, ·)`, which
converges to `m` at each point of the upper half-plane
(`TauCeti.tendsto_diracWeylFunction_indicator_Icc`); the imaginary parts are the real parts of
the Herglotz transforms of the circle measures.

## Main results

* `TauCeti.tendsto_toCircle_diracSpectralMeasure_indicator_Icc`,
  `TauCeti.tendsto_toCircle_diracDirichletSpectralMeasure_indicator_Icc`: weak convergence of the
  truncated spectral measures.
* `TauCeti.diracWeylFunction_indicator_Icc_eq_re_add_I_mul_herglotzTransform`,
  `TauCeti.neg_inv_diracWeylFunction_indicator_Icc_eq_re_add_I_mul_herglotzTransform`,
  `TauCeti.coe_mass_toCircle_diracSpectralMeasure_indicator_Icc`,
  `TauCeti.coe_mass_toCircle_diracDirichletSpectralMeasure_indicator_Icc`: the Weyl function
  `m_T` of the truncated potential and `-1 / m_T` as Herglotz transforms, and the total masses
  `Im m_T(i)` and `Im(-1 / m_T(i))`. The circle measures have no atom at `1`, and only integrability
  of `q` on `[0, T]` is needed.
* `TauCeti.tendsto_coe_mass_toCircle_diracSpectralMeasure_indicator_Icc`,
  `TauCeti.tendsto_coe_mass_toCircle_diracDirichletSpectralMeasure_indicator_Icc`: the masses of
  the truncated circle measures converge to `Im m(i)` and `Im(-1 / m(i))`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022).
-/

public section

open Complex Filter MeasureTheory Set
open scoped NNReal Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ}

/-- The Weyl function `m_T` of the potential cut off to `[0, T]` is the Herglotz transform of the
circle measure `ν_T` of its Neumann spectral measure, which has no atom at `1`:
`m_T(z) = Re m_T(i) + i H_{ν_T}((z - i) / (z + i))`. -/
theorem diracWeylFunction_indicator_Icc_eq_re_add_I_mul_herglotzTransform
    {T : ℝ} (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.im) :
    diracWeylFunction ((Icc 0 T).indicator q) z =
      (diracWeylFunction ((Icc 0 T).indicator q) I).re +
        I * ((isPoissonFinite_diracSpectralMeasure_indicator_Icc hq).toCircle 0 :
          Measure Circle).herglotzTransform ((z - I) / (z + I)) :=
  diracWeylFunction_eq_re_add_I_mul_herglotzTransform
    (hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet) (fun w hw ↦ by
    rw [NNReal.coe_zero, zero_mul, zero_add, im_diracWeylFunction_indicator_Icc hq hT hw]) hz

/-- The function `-1 / m_T` of the potential cut off to `[0, T]` is the Herglotz transform of the
circle measure `ν~_T` of its Dirichlet spectral measure, which has no atom at `1`:
`-1 / m_T(z) = Re(-1 / m_T(i)) + i H_{ν~_T}((z - i) / (z + i))`. -/
theorem neg_inv_diracWeylFunction_indicator_Icc_eq_re_add_I_mul_herglotzTransform
    {T : ℝ} (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.im) :
    -(diracWeylFunction ((Icc 0 T).indicator q) z)⁻¹ =
      (-(diracWeylFunction ((Icc 0 T).indicator q) I)⁻¹).re +
        I * ((isPoissonFinite_diracDirichletSpectralMeasure_indicator_Icc hq).toCircle 0 :
          Measure Circle).herglotzTransform ((z - I) / (z + I)) :=
  neg_inv_diracWeylFunction_eq_re_add_I_mul_herglotzTransform
    (hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet) (fun w hw ↦ by
    rw [NNReal.coe_zero, zero_mul, zero_add, im_neg_inv_diracWeylFunction_indicator_Icc hq hT hw])
    hz

/-- The total mass of the circle measure `ν_T` of the Neumann spectral measure of the potential cut
off to `[0, T]` is `Im m_T(i)`. -/
theorem coe_mass_toCircle_diracSpectralMeasure_indicator_Icc {T : ℝ}
    (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) :
    (((isPoissonFinite_diracSpectralMeasure_indicator_Icc hq).toCircle 0).mass : ℝ) =
      (diracWeylFunction ((Icc 0 T).indicator q) I).im := by
  rw [IsPoissonFinite.coe_mass_toCircle, NNReal.coe_zero, zero_add,
    im_diracWeylFunction_indicator_Icc hq hT (by simp)]

/-- The total mass of the circle measure `ν~_T` of the Dirichlet spectral measure of the potential
cut off to `[0, T]` is `Im(-1 / m_T(i))`. -/
theorem coe_mass_toCircle_diracDirichletSpectralMeasure_indicator_Icc
    {T : ℝ} (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) :
    (((isPoissonFinite_diracDirichletSpectralMeasure_indicator_Icc hq).toCircle 0).mass : ℝ) =
      (-(diracWeylFunction ((Icc 0 T).indicator q) I)⁻¹).im := by
  rw [IsPoissonFinite.coe_mass_toCircle, NNReal.coe_zero, zero_add,
    im_neg_inv_diracWeylFunction_indicator_Icc hq hT (by simp)]

/-- The total masses `ν_T(X) = Im m_T(i)` of the truncated Neumann circle measures converge to
`Im m(i)`, the total mass of the limit measure
(`TauCeti.coe_mass_toCircle_diracSpectralMeasure`). -/
theorem tendsto_coe_mass_toCircle_diracSpectralMeasure_indicator_Icc
    (hq : LocallyIntegrableOn q (Ici 0)) :
    Tendsto
      (fun T ↦ (((isPoissonFinite_diracSpectralMeasure_indicator_Icc
        (hq.integrableOn_Icc_of_Ici T)).toCircle 0).mass : ℝ))
      atTop (𝓝 (diracWeylFunction q I).im) := by
  refine ((continuous_im.tendsto _).comp
    (tendsto_diracWeylFunction_indicator_Icc hq (z := I) (by simp))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [Function.comp_apply,
    coe_mass_toCircle_diracSpectralMeasure_indicator_Icc (hq.integrableOn_Icc_of_Ici T) hT]

/-- The total masses `ν~_T(X) = Im(-1 / m_T(i))` of the truncated Dirichlet circle measures
converge to `Im(-1 / m(i))`, the total mass of the limit measure
(`TauCeti.coe_mass_toCircle_diracDirichletSpectralMeasure`). -/
theorem tendsto_coe_mass_toCircle_diracDirichletSpectralMeasure_indicator_Icc
    (hq : LocallyIntegrableOn q (Ici 0)) :
    Tendsto (fun T ↦ (((isPoissonFinite_diracDirichletSpectralMeasure_indicator_Icc
        (hq.integrableOn_Icc_of_Ici T)).toCircle 0).mass : ℝ))
      atTop (𝓝 (-(diracWeylFunction q I)⁻¹).im) := by
  refine ((continuous_im.tendsto _).comp
    ((tendsto_diracWeylFunction_indicator_Icc hq (z := I) (by simp)).inv₀
      (diracWeylFunction_ne_zero hq (by simp))).neg).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [Function.comp_apply,
    coe_mass_toCircle_diracDirichletSpectralMeasure_indicator_Icc (hq.integrableOn_Icc_of_Ici T) hT]

/-- **Weak convergence of the truncated Neumann spectral measures.** Let `μ_T` be the Neumann
spectral measure of the potential cut off to `[0, T]`, and let `Im m = β Im z + P[μ]` with `μ` that
of the potential itself. On the circle, `C_*(dμ_T / (π (1 + x²)))` converges weakly to
`C_*(dμ / (π (1 + x²))) + β δ₁` as `T → ∞`. -/
theorem tendsto_toCircle_diracSpectralMeasure_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (diracWeylFunction q z).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z) :
    Tendsto (fun T ↦ (isPoissonFinite_diracSpectralMeasure_indicator_Icc
        (hq.integrableOn_Icc_of_Ici T)).toCircle 0)
      atTop (𝓝 ((isPoissonFinite_diracSpectralMeasure hq).toCircle β)) := by
  refine IsPoissonFinite.tendsto_toCircle _ _ fun z hz ↦ ?_
  rw [← hβ z hz]
  refine ((continuous_im.tendsto _).comp (tendsto_diracWeylFunction_indicator_Icc hq hz)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp [im_diracWeylFunction_indicator_Icc (hq.integrableOn_Icc_of_Ici T) hT hz]

/-- **Weak convergence of the truncated Dirichlet spectral measures**, as in
`TauCeti.tendsto_toCircle_diracSpectralMeasure_indicator_Icc`, for `Im(-1 / m) = β Im z + P[μ~]`. -/
theorem tendsto_toCircle_diracDirichletSpectralMeasure_indicator_Icc
    (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (-(diracWeylFunction q z)⁻¹).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracDirichletSpectralMeasure q) z) :
    Tendsto
      (fun T ↦ (isPoissonFinite_diracDirichletSpectralMeasure_indicator_Icc
        (hq.integrableOn_Icc_of_Ici T)).toCircle 0)
      atTop (𝓝 ((isPoissonFinite_diracDirichletSpectralMeasure hq).toCircle β)) := by
  refine IsPoissonFinite.tendsto_toCircle _ _ fun z hz ↦ ?_
  rw [← hβ z hz]
  refine ((continuous_im.tendsto _).comp ((tendsto_diracWeylFunction_indicator_Icc hq hz).inv₀
    (diracWeylFunction_ne_zero hq hz)).neg).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [NNReal.coe_zero, zero_mul, zero_add,
    ← im_neg_inv_diracWeylFunction_indicator_Icc (hq.integrableOn_Icc_of_Ici T) hT hz,
    Function.comp_apply]

end TauCeti
