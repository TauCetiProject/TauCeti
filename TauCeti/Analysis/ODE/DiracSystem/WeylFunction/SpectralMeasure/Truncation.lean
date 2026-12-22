/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.CircleMeasure
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure
import TauCeti.Analysis.ODE.DiracSystem.ChainRule
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.CompactSupport
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.CompactSupport
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak convergence of the spectral measures of truncated potentials

Let `q` be locally integrable on `[0, ∞)` and let `μ_T` be the Neumann spectral measure of the
potential `q` cut off to `[0, T]`, which is `dx / |E(T, x)|²`. As `T → ∞`, the finite measures
`C_*(dμ_T / (π (1 + x²)))` on the circle, `C` being the boundary Cayley map, converge weakly to
`C_*(dμ / (π (1 + x²))) + β δ₁`, where `μ` is the Neumann spectral measure of `q` and `β ≥ 0` is the
coefficient in `Im m(z) = β Im z + P[μ](z)`. The same holds for the Dirichlet spectral measures.

The Weyl function of the truncated potential is the Weyl approximant `-E~(T, ·) / E(T, ·)`, which
converges to `m` at each point of the upper half-plane; the imaginary parts are the real parts of
the Herglotz transforms of the circle measures.

## Main results

* `TauCeti.diracWeylFunction_indicator_Icc`: the Weyl function of a truncated potential.
* `TauCeti.tendsto_toCircle_diracSpectralMeasure`,
  `TauCeti.tendsto_toCircle_diracDirichletSpectralMeasure`: weak convergence of the truncated
  spectral measures.
* `TauCeti.diracWeylFunction_eq_re_add_I_mul_herglotzTransform`: the Weyl function as a Herglotz
  transform, and `TauCeti.coe_mass_toCircle_diracSpectralMeasure`: the total mass is `Im m(i)`.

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

/-- Cutting off a potential that is locally integrable on `[0, ∞)` to `[0, T]` keeps it so. -/
theorem locallyIntegrableOn_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0)) (T : ℝ) :
    LocallyIntegrableOn ((Icc 0 T).indicator q) (Ici 0) :=
  (hq.mono_set inter_subset_left).indicator_of_closure measurableSet_Icc.nullMeasurableSet

/-- The potential cut off to `[0, T]` vanishes on `(T, ∞)`. -/
private theorem ae_indicator_Icc_eq_zero (q : ℝ → ℂ) (T : ℝ) :
    ∀ᵐ u, u ∈ Ioi T → (Icc 0 T).indicator q u = 0 :=
  .of_forall fun _ hu ↦ indicator_of_notMem (s := Icc 0 T) (fun h ↦ h.2.not_gt hu) q

/-- **The Weyl function of a truncated potential** is the Weyl approximant: for the potential cut
off to `[0, T]`, `m_T(z) = -E~(T, z) / E(T, z)`. -/
theorem diracWeylFunction_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    {z : ℂ} (hz : 0 < z.im) :
    diracWeylFunction ((Icc 0 T).indicator q) z =
      -diracHermiteBiehlerDirichlet q T z / diracHermiteBiehler q T z := by
  rw [diracWeylFunction_eq_of_ae_eq_zero (locallyIntegrableOn_indicator_Icc hq T) hT
    (ae_indicator_Icc_eq_zero q T) hz, diracHermiteBiehler_def, diracHermiteBiehlerDirichlet_def,
    diracFundamentalMatrix_indicator hT, ← diracHermiteBiehler_def,
    ← diracHermiteBiehlerDirichlet_def]

/-- The Weyl functions of the truncated potentials converge to that of the potential. -/
theorem tendsto_diracWeylFunction_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0)) {z : ℂ}
    (hz : 0 < z.im) :
    Tendsto (fun T ↦ diracWeylFunction ((Icc 0 T).indicator q) z) atTop
      (𝓝 (diracWeylFunction q z)) :=
  (tendsto_neg_div_diracWeylFunction hq hz).congr' <| by
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact (diracWeylFunction_indicator_Icc hq hT hz).symm

/-- The Neumann spectral measure of the potential cut off to `[0, T]` is `dx / |E(T, x)|²`. -/
theorem diracSpectralMeasure_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) : diracSpectralMeasure ((Icc 0 T).indicator q) =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹ := by
  rw [diracSpectralMeasure_eq_withDensity_of_ae_eq_zero (locallyIntegrableOn_indicator_Icc hq T) hT
    (ae_indicator_Icc_eq_zero q T)]
  simp_rw [diracHermiteBiehler_def, diracFundamentalMatrix_indicator hT]

/-- For a truncated potential, `Im m_T = P[μ_T]`: there is no mass at infinity. -/
theorem im_diracWeylFunction_indicator_Icc (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    {z : ℂ} (hz : 0 < z.im) :
    (diracWeylFunction ((Icc 0 T).indicator q) z).im =
      upperHalfPlanePoissonIntegral (diracSpectralMeasure ((Icc 0 T).indicator q)) z := by
  rw [diracSpectralMeasure_eq_withDensity_of_ae_eq_zero (locallyIntegrableOn_indicator_Icc hq T) hT
    (ae_indicator_Icc_eq_zero q T),
    im_diracWeylFunction_eq_of_ae_eq_zero (locallyIntegrableOn_indicator_Icc hq T) hT
      (ae_indicator_Icc_eq_zero q T) hz]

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

/-- The total mass of the circle measure of the Neumann spectral measure is `Im m(i)`. -/
theorem coe_mass_toCircle_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (diracWeylFunction q z).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z) :
    (((isPoissonFinite_diracSpectralMeasure hq).toCircle β).mass : ℝ) =
      (diracWeylFunction q I).im := by
  rw [IsPoissonFinite.coe_mass_toCircle, hβ I (by simp), I_im, mul_one]

/-- **Weak convergence of the truncated Neumann spectral measures.** Let `μ_T` be the Neumann
spectral measure of the potential cut off to `[0, T]`, and let `Im m = β Im z + P[μ]` with `μ` that
of the potential itself. On the circle, `C_*(dμ_T / (π (1 + x²)))` converges weakly to
`C_*(dμ / (π (1 + x²))) + β δ₁` as `T → ∞`. -/
theorem tendsto_toCircle_diracSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0)) {β : ℝ≥0}
    (hβ : ∀ z ∈ upperHalfPlaneSet, (diracWeylFunction q z).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracSpectralMeasure q) z) :
    Tendsto (fun T ↦ (isPoissonFinite_diracSpectralMeasure
        (locallyIntegrableOn_indicator_Icc hq T)).toCircle 0)
      atTop (𝓝 ((isPoissonFinite_diracSpectralMeasure hq).toCircle β)) := by
  refine IsPoissonFinite.tendsto_toCircle _ _ fun z hz ↦ ?_
  rw [← hβ z hz]
  refine ((continuous_im.tendsto _).comp (tendsto_diracWeylFunction_indicator_Icc hq hz)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp [im_diracWeylFunction_indicator_Icc hq hT hz]

/-- **Weak convergence of the truncated Dirichlet spectral measures**, as in
`TauCeti.tendsto_toCircle_diracSpectralMeasure`, for `Im(-1 / m) = β Im z + P[μ~]`. -/
theorem tendsto_toCircle_diracDirichletSpectralMeasure (hq : LocallyIntegrableOn q (Ici 0))
    {β : ℝ≥0} (hβ : ∀ z ∈ upperHalfPlaneSet, (-(diracWeylFunction q z)⁻¹).im =
      β * z.im + upperHalfPlanePoissonIntegral (diracDirichletSpectralMeasure q) z) :
    Tendsto (fun T ↦
        (isPoissonFinite_diracDirichletSpectralMeasure
          (locallyIntegrableOn_indicator_Icc hq T)).toCircle 0)
      atTop (𝓝 ((isPoissonFinite_diracDirichletSpectralMeasure hq).toCircle β)) := by
  have h := tendsto_toCircle_diracSpectralMeasure hq.neg (β := β) fun z hz ↦ by
    rw [diracWeylFunction_neg_potential hq hz, hβ z hz, diracSpectralMeasure_neg_potential hq]
  simpa only [indicator_neg', diracSpectralMeasure_neg_potential hq,
    diracSpectralMeasure_neg_potential (locallyIntegrableOn_indicator_Icc hq _)] using h

end TauCeti
