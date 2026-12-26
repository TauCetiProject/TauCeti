/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Density
import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Bounds
import TauCeti.Analysis.ODE.DiracSystem.RealAxis
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.CompactSupport
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The spectral measures of a compactly supported potential

Let `q` be locally integrable on `[0, ∞)` and vanish almost everywhere on `(T, ∞)` for some
`T ≥ 0`. Then the Weyl function is `m = -E~(T, ·) / E(T, ·)` on the upper half-plane
(`TauCeti.diracWeylFunction_eq_of_ae_eq_zero`). On the closed upper half-plane `E(T, ·)` does not
vanish and `‖E~(T, ·) / E(T, ·)‖ ≤ e^{2‖q‖₁}`
(`TauCeti.norm_diracHermiteBiehlerDirichlet_div_diracHermiteBiehler_le`), so the quotient is
bounded, holomorphic near the closed half-plane and continuous up to the real axis, where
`Im(-E~/E) = 1 / |E|²` (`TauCeti.im_neg_div_diracHermiteBiehler_ofReal`). The Poisson
representation with continuous boundary values then gives `β = 0` and `μ_q = dx / |E(T, x)|²`.
The Dirichlet statements `μ~_q = dx / |E~(T, x)|²` follow for the potential `-q`, whose Weyl
function is `-1 / m` and whose Hermite–Biehler function is `i E~`.

## Main results

* `TauCeti.isPoissonFinite_withDensity_inv_norm_sq_diracHermiteBiehler`,
  `TauCeti.isPoissonFinite_withDensity_inv_norm_sq_diracHermiteBiehlerDirichlet`: for every `t`
  the measures `dx / |E(t, x)|²` and `dx / |E~(t, x)|²` are Poisson-finite.
* `TauCeti.diracSpectralMeasure_eq_withDensity_of_ae_eq_zero`: `μ_q = dx / |E(T, x)|²`.
* `TauCeti.diracDirichletSpectralMeasure_eq_withDensity_of_ae_eq_zero`: `μ~_q = dx / |E~(T, x)|²`.
* `TauCeti.im_diracWeylFunction_eq_of_ae_eq_zero`,
  `TauCeti.im_neg_inv_diracWeylFunction_eq_of_ae_eq_zero`: `Im m = P[μ_q]` and
  `Im(-1 / m) = P[μ~_q]` on the upper half-plane, so `β = 0`.
* `TauCeti.diracSpectralMeasure_indicator_Icc`,
  `TauCeti.diracDirichletSpectralMeasure_indicator_Icc`: for `q` cut off to `[0, T]` the spectral
  measures are `dx / |E(T, x)|²` and `dx / |E~(T, x)|²`. Only integrability of `q` on `[0, T]` is
  needed.
* `TauCeti.isPoissonFinite_diracSpectralMeasure_indicator_Icc`,
  `TauCeti.isPoissonFinite_diracDirichletSpectralMeasure_indicator_Icc`: these measures are
  Poisson-finite.
* `TauCeti.rnDeriv_diracSpectralMeasure_indicator_Icc`,
  `TauCeti.rnDeriv_diracDirichletSpectralMeasure_indicator_Icc`: their densities with respect to
  Lebesgue measure.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286
  (2022).
-/

public section

open Complex Filter MeasureTheory Set
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ}

/-- The measure `dx / |E(t, x)|²` is Poisson-finite. -/
theorem isPoissonFinite_withDensity_inv_norm_sq_diracHermiteBiehler
    (hq : IntegrableOn q (uIcc 0 t)) :
    IsPoissonFinite
      (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q t x‖ ^ 2)⁻¹) :=
  isPoissonFinite_withDensity_inv_norm_sq_of_le
    ((differentiable_diracHermiteBiehler hq).continuous.comp continuous_ofReal).aestronglyMeasurable
    (Real.exp_pos _) (exp_neg_le_norm_diracHermiteBiehler_ofReal hq)

/-- The measure `dx / |E~(t, x)|²` is Poisson-finite. -/
theorem isPoissonFinite_withDensity_inv_norm_sq_diracHermiteBiehlerDirichlet
    (hq : IntegrableOn q (uIcc 0 t)) :
    IsPoissonFinite (volume.withDensity fun x : ℝ ↦
      ENNReal.ofReal (‖diracHermiteBiehlerDirichlet q t x‖ ^ 2)⁻¹) :=
  isPoissonFinite_withDensity_inv_norm_sq_of_le
    ((differentiable_diracHermiteBiehlerDirichlet hq).continuous.comp
      continuous_ofReal).aestronglyMeasurable
    (Real.exp_pos _) (exp_neg_le_norm_diracHermiteBiehlerDirichlet_ofReal hq)

/-- **The Neumann spectral measure of a compactly supported potential.** If `q` is locally
integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then
`Im m = P[dx / |E(T, x)|²]` on the upper half-plane. -/
theorem im_diracWeylFunction_eq_of_ae_eq_zero (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) {z : ℂ} (hz : 0 < z.im) :
    (diracWeylFunction q z).im = upperHalfPlanePoissonIntegral
      (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹) z := by
  have hqT := hq.integrableOn_Icc_of_Ici T
  have hqT' : IntegrableOn q (uIcc 0 T) := uIcc_of_le hT ▸ hqT
  have hd (w : ℂ) (hw : 0 ≤ w.im) : DifferentiableAt ℂ
      (fun w ↦ -diracHermiteBiehlerDirichlet q T w / diracHermiteBiehler q T w) w :=
    ((differentiable_diracHermiteBiehlerDirichlet hqT').fun_neg w).div
      (differentiable_diracHermiteBiehler hqT' w) (diracHermiteBiehler_ne_zero hqT hT hw)
  have him (x : ℝ) :
      (-diracHermiteBiehlerDirichlet q T x / diracHermiteBiehler q T x).im =
        (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹ :=
    im_neg_div_diracHermiteBiehler_ofReal hqT hT x
  rw [diracWeylFunction_eq_of_ae_eq_zero hq hT h hz,
    im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn
      (fun w hw ↦ (hd w (le_of_lt hw)).differentiableWithinAt)
      (fun w hw ↦ (hd w hw).continuousAt.continuousWithinAt)
      (fun w hw ↦ by
        rw [neg_div, norm_neg]
        exact norm_diracHermiteBiehlerDirichlet_div_diracHermiteBiehler_le hqT hT (le_of_lt hw))
      (fun x ↦ (him x).symm ▸ by positivity) hz]
  simp_rw [him]

/-- **The Dirichlet spectral measure of a compactly supported potential.** If `q` is locally
integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then
`Im(-1 / m) = P[dx / |E~(T, x)|²]` on the upper half-plane. -/
theorem im_neg_inv_diracWeylFunction_eq_of_ae_eq_zero (hq : LocallyIntegrableOn q (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) {z : ℂ} (hz : 0 < z.im) :
    (-(diracWeylFunction q z)⁻¹).im = upperHalfPlanePoissonIntegral
      (volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (‖diracHermiteBiehlerDirichlet q T x‖ ^ 2)⁻¹) z := by
  rw [← diracWeylFunction_neg_potential hq hz,
    im_diracWeylFunction_eq_of_ae_eq_zero hq.neg hT (h.mono fun u hu hu' ↦ by simp [hu hu']) hz]
  simp_rw [norm_diracHermiteBiehler_neg_potential hq hT]

/-- **`μ_q = dx / |E(T, x)|²` for a compactly supported potential.** If `q` is locally integrable
on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then the Neumann
spectral measure is `dx / |E(T, x)|²`. -/
theorem diracSpectralMeasure_eq_withDensity_of_ae_eq_zero (hq : LocallyIntegrableOn q (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) :
    diracSpectralMeasure q =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹ :=
  (eq_diracSpectralMeasure_of_im_eq hq
    (isPoissonFinite_withDensity_inv_norm_sq_diracHermiteBiehler
      (uIcc_of_le hT ▸ hq.integrableOn_Icc_of_Ici T)) (β := 0) fun z hz ↦ by
      rw [zero_mul, zero_add, im_diracWeylFunction_eq_of_ae_eq_zero hq hT h hz]).symm

/-- **`μ~_q = dx / |E~(T, x)|²` for a compactly supported potential.** If `q` is locally
integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then the
Dirichlet spectral measure is `dx / |E~(T, x)|²`. -/
theorem diracDirichletSpectralMeasure_eq_withDensity_of_ae_eq_zero
    (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ} (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) :
    diracDirichletSpectralMeasure q =
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (‖diracHermiteBiehlerDirichlet q T x‖ ^ 2)⁻¹ := by
  rw [← diracSpectralMeasure_neg_potential hq,
    diracSpectralMeasure_eq_withDensity_of_ae_eq_zero hq.neg hT
      (h.mono fun u hu hu' ↦ by simp [hu hu'])]
  simp_rw [norm_diracHermiteBiehler_neg_potential hq hT]

/-! ### Truncated potentials -/

/-- The Neumann spectral measure of the potential cut off to `[0, T]` is Poisson-finite. -/
theorem isPoissonFinite_diracSpectralMeasure_indicator_Icc {T : ℝ}
    (hq : IntegrableOn q (Icc 0 T)) :
    IsPoissonFinite (diracSpectralMeasure ((Icc 0 T).indicator q)) :=
  isPoissonFinite_diracSpectralMeasure
    (hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet)

/-- The Dirichlet spectral measure of the potential cut off to `[0, T]` is Poisson-finite. -/
theorem isPoissonFinite_diracDirichletSpectralMeasure_indicator_Icc {T : ℝ}
    (hq : IntegrableOn q (Icc 0 T)) :
    IsPoissonFinite (diracDirichletSpectralMeasure ((Icc 0 T).indicator q)) :=
  isPoissonFinite_diracDirichletSpectralMeasure
    (hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet)

/-- The Neumann spectral measure of the potential cut off to `[0, T]` is `dx / |E(T, x)|²`. -/
theorem diracSpectralMeasure_indicator_Icc {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (hT : 0 ≤ T) : diracSpectralMeasure ((Icc 0 T).indicator q) =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹ := by
  rw [diracSpectralMeasure_eq_withDensity_of_ae_eq_zero
    (hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet) hT
    (ae_indicator_Icc_eq_zero_of_mem_Ioi q 0 T)]
  simp_rw [diracHermiteBiehler_indicator hT]

/-- The Dirichlet spectral measure of the potential cut off to `[0, T]` is
`dx / |E~(T, x)|²`. -/
theorem diracDirichletSpectralMeasure_indicator_Icc {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (hT : 0 ≤ T) : diracDirichletSpectralMeasure ((Icc 0 T).indicator q) =
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (‖diracHermiteBiehlerDirichlet q T x‖ ^ 2)⁻¹ := by
  rw [diracDirichletSpectralMeasure_eq_withDensity_of_ae_eq_zero
    (hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet) hT
    (ae_indicator_Icc_eq_zero_of_mem_Ioi q 0 T)]
  simp_rw [diracHermiteBiehlerDirichlet_indicator hT]

/-- For `q` integrable on `[0, T]`, the density of the Neumann spectral measure of the potential
cut off to `[0, T]` is `1 / |E(T, x)|²` almost everywhere. -/
theorem rnDeriv_diracSpectralMeasure_indicator_Icc {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (hT : 0 ≤ T) : (diracSpectralMeasure ((Icc 0 T).indicator q)).rnDeriv volume =ᵐ[volume]
      fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹ := by
  have hc : Continuous fun x : ℝ ↦ diracHermiteBiehler q T x :=
    (differentiable_diracHermiteBiehler (uIcc_of_le hT ▸ hq)).continuous.comp continuous_ofReal
  rw [diracSpectralMeasure_indicator_Icc hq hT]
  exact Measure.rnDeriv_withDensity volume (hc.measurable.norm.pow_const 2).inv.ennreal_ofReal

/-- For `q` integrable on `[0, T]`, the density of the Dirichlet spectral measure of the potential
cut off to `[0, T]` is `1 / |E~(T, x)|²` almost everywhere. -/
theorem rnDeriv_diracDirichletSpectralMeasure_indicator_Icc {T : ℝ}
    (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T) :
    (diracDirichletSpectralMeasure ((Icc 0 T).indicator q)).rnDeriv volume =ᵐ[volume]
      fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehlerDirichlet q T x‖ ^ 2)⁻¹ := by
  have hc : Continuous fun x : ℝ ↦ diracHermiteBiehlerDirichlet q T x :=
    (differentiable_diracHermiteBiehlerDirichlet (uIcc_of_le hT ▸ hq)).continuous.comp
      continuous_ofReal
  rw [diracDirichletSpectralMeasure_indicator_Icc hq hT]
  exact Measure.rnDeriv_withDensity volume (hc.measurable.norm.pow_const 2).inv.ennreal_ofReal

/-- For a truncated potential, `Im m_T = P[μ_T]`: there is no mass at infinity. -/
theorem im_diracWeylFunction_indicator_Icc {T : ℝ} (hq : IntegrableOn q (Icc 0 T)) (hT : 0 ≤ T)
    {z : ℂ} (hz : 0 < z.im) :
    (diracWeylFunction ((Icc 0 T).indicator q) z).im =
      upperHalfPlanePoissonIntegral (diracSpectralMeasure ((Icc 0 T).indicator q)) z := by
  have hq' : LocallyIntegrableOn ((Icc 0 T).indicator q) (Ici 0) :=
    hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet
  have h0 := ae_indicator_Icc_eq_zero_of_mem_Ioi (μ := volume) q 0 T
  rw [diracSpectralMeasure_eq_withDensity_of_ae_eq_zero hq' hT h0,
    im_diracWeylFunction_eq_of_ae_eq_zero hq' hT h0 hz]

/-- For a truncated potential, `Im(-1 / m_T) = P[μ~_T]`: there is no mass at infinity. -/
theorem im_neg_inv_diracWeylFunction_indicator_Icc {T : ℝ} (hq : IntegrableOn q (Icc 0 T))
    (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.im) :
    (-(diracWeylFunction ((Icc 0 T).indicator q) z)⁻¹).im =
      upperHalfPlanePoissonIntegral (diracDirichletSpectralMeasure ((Icc 0 T).indicator q)) z := by
  have hq' : LocallyIntegrableOn ((Icc 0 T).indicator q) (Ici 0) :=
    hq.locallyIntegrableOn_indicator measurableSet_Icc.nullMeasurableSet
  have h0 := ae_indicator_Icc_eq_zero_of_mem_Ioi (μ := volume) q 0 T
  rw [diracDirichletSpectralMeasure_eq_withDensity_of_ae_eq_zero hq' hT h0,
    im_neg_inv_diracWeylFunction_eq_of_ae_eq_zero hq' hT h0 hz]

end TauCeti
