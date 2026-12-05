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
(`TauCeti.diracWeylFunction_eq_of_ae_eq_zero`), and the Dirichlet Weyl function is
`-1 / m = E(T, ·) / E~(T, ·)`. On the closed upper half-plane, `E(T, z)` and `E~(T, z)` are
`e^{-iTz}` times factors of modulus between `e^{-‖q‖₁}` and `e^{‖q‖₁}`
(`TauCeti.norm_diracHermiteBiehler_div_exp_bounds`), so both quotients are bounded, holomorphic
near the closed half-plane and continuous up to the real axis, where
`Im(-E~/E) = 1 / |E|²` and `Im(E/E~) = 1 / |E~|²` (`TauCeti.im_neg_div_diracHermiteBiehler_ofReal`,
`TauCeti.im_div_diracHermiteBiehlerDirichlet_ofReal`). The Poisson representation with continuous
boundary values then gives `β = 0`, `μ_q = dx / |E(T, x)|²` and `μ~_q = dx / |E~(T, x)|²`.

## Main results

* `TauCeti.diracSpectralMeasure_eq_withDensity_of_ae_eq_zero`: `μ_q = dx / |E(T, x)|²`.
* `TauCeti.diracDirichletSpectralMeasure_eq_withDensity_of_ae_eq_zero`: `μ~_q = dx / |E~(T, x)|²`.
* `TauCeti.im_diracWeylFunction_eq_of_ae_eq_zero`,
  `TauCeti.im_neg_inv_diracWeylFunction_eq_of_ae_eq_zero`: `Im m = P[μ_q]` and
  `Im(-1 / m) = P[μ~_q]` on the upper half-plane, so `β = 0`.
-/

public section

open Complex Filter MeasureTheory Set
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {q : ℝ → ℂ} {t : ℝ}

/-- If `a / e` is at least `e^{-c}` and `b / e` at most `e^c` in norm, then `a ≠ 0` and
`‖b / a‖ ≤ e^{2c}`. -/
private theorem ne_zero_and_norm_div_le {a b e : ℂ} {c : ℝ} (ha : Real.exp (-c) ≤ ‖a / e‖)
    (hb : ‖b / e‖ ≤ Real.exp c) : a ≠ 0 ∧ ‖b / a‖ ≤ Real.exp (2 * c) := by
  have hpos : 0 < ‖a / e‖ := (Real.exp_pos _).trans_le ha
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hpos
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at hpos
  refine ⟨ha0, ?_⟩
  have hq : b / a = (b / e) / (a / e) := by field_simp
  rw [hq, norm_div, div_le_iff₀ hpos]
  calc ‖b / e‖ ≤ Real.exp c := hb
    _ = Real.exp (2 * c) * Real.exp (-c) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (2 * c) * ‖a / e‖ := by gcongr

/-- On the closed upper half-plane, `E(t, z) ≠ 0` and `|E~(t, z) / E(t, z)| ≤ e^{2‖q‖₁}`. -/
private theorem diracHermiteBiehler_ne_zero_and_norm_div_le (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) {z : ℂ} (hz : 0 ≤ z.im) :
    diracHermiteBiehler q t z ≠ 0 ∧
      ‖diracHermiteBiehlerDirichlet q t z / diracHermiteBiehler q t z‖ ≤
        Real.exp (2 * ∫ s in (0 : ℝ)..t, ‖q s‖) :=
  ne_zero_and_norm_div_le (norm_diracHermiteBiehler_div_exp_bounds hq ht hz).1
    (norm_diracHermiteBiehlerDirichlet_div_exp_bounds hq ht hz).2

/-- On the closed upper half-plane, `E~(t, z) ≠ 0` and `|E(t, z) / E~(t, z)| ≤ e^{2‖q‖₁}`. -/
private theorem diracHermiteBiehlerDirichlet_ne_zero_and_norm_div_le
    (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) {z : ℂ} (hz : 0 ≤ z.im) :
    diracHermiteBiehlerDirichlet q t z ≠ 0 ∧
      ‖diracHermiteBiehler q t z / diracHermiteBiehlerDirichlet q t z‖ ≤
        Real.exp (2 * ∫ s in (0 : ℝ)..t, ‖q s‖) :=
  ne_zero_and_norm_div_le (norm_diracHermiteBiehlerDirichlet_div_exp_bounds hq ht hz).1
    (norm_diracHermiteBiehler_div_exp_bounds hq ht hz).2

/-- A quotient of entire functions whose denominator does not vanish on the closed upper
half-plane is holomorphic on the open half-plane and continuous on the closed one. -/
private theorem differentiableOn_and_continuousOn_div {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hne : ∀ z : ℂ, 0 ≤ z.im → g z ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ f z / g z) upperHalfPlaneSet ∧
      ContinuousOn (fun z ↦ f z / g z) {z : ℂ | 0 ≤ z.im} :=
  ⟨fun z hz ↦ ((hf z).div (hg z) (hne z (le_of_lt hz))).differentiableWithinAt,
    fun z hz ↦ ((hf z).div (hg z) (hne z hz)).continuousAt.continuousWithinAt⟩

/-- **The Neumann spectral measure of a compactly supported potential.** If `q` is locally
integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then
`Im m = P[dx / |E(T, x)|²]` on the upper half-plane. -/
theorem im_diracWeylFunction_eq_of_ae_eq_zero (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) {z : ℂ} (hz : 0 < z.im) :
    (diracWeylFunction q z).im = upperHalfPlanePoissonIntegral
      (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹) z := by
  have hqT := hq.integrableOn_Icc_of_Ici T
  have hqT' : IntegrableOn q (uIcc 0 T) := uIcc_of_le hT ▸ hqT
  obtain ⟨hd, hc⟩ := differentiableOn_and_continuousOn_div
    (differentiable_diracHermiteBiehlerDirichlet hqT').fun_neg
    (differentiable_diracHermiteBiehler hqT')
    fun w hw ↦ (diracHermiteBiehler_ne_zero_and_norm_div_le hqT hT hw).1
  have hS (w : ℂ) (hw : 0 ≤ w.im) :
      ‖-diracHermiteBiehlerDirichlet q T w / diracHermiteBiehler q T w‖ ≤
        Real.exp (2 * ∫ s in (0 : ℝ)..T, ‖q s‖) := by
    rw [neg_div, norm_neg]
    exact (diracHermiteBiehler_ne_zero_and_norm_div_le hqT hT hw).2
  have him (x : ℝ) :
      (-diracHermiteBiehlerDirichlet q T x / diracHermiteBiehler q T x).im =
        (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹ :=
    im_neg_div_diracHermiteBiehler_ofReal hqT hT x
  rw [diracWeylFunction_eq_of_ae_eq_zero hq hT h hz,
    im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn hd hc hS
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
  have hqT := hq.integrableOn_Icc_of_Ici T
  have hqT' : IntegrableOn q (uIcc 0 T) := uIcc_of_le hT ▸ hqT
  obtain ⟨hd, hc⟩ := differentiableOn_and_continuousOn_div
    (differentiable_diracHermiteBiehler hqT') (differentiable_diracHermiteBiehlerDirichlet hqT')
    fun w hw ↦ (diracHermiteBiehlerDirichlet_ne_zero_and_norm_div_le hqT hT hw).1
  have him (x : ℝ) :
      (diracHermiteBiehler q T x / diracHermiteBiehlerDirichlet q T x).im =
        (‖diracHermiteBiehlerDirichlet q T x‖ ^ 2)⁻¹ :=
    im_div_diracHermiteBiehlerDirichlet_ofReal hqT hT x
  have hm : -(diracWeylFunction q z)⁻¹ =
      diracHermiteBiehler q T z / diracHermiteBiehlerDirichlet q T z := by
    rw [diracWeylFunction_eq_of_ae_eq_zero hq hT h hz, neg_div, inv_neg, neg_neg, inv_div]
  rw [hm, im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn hd hc
      (fun w hw ↦ (diracHermiteBiehlerDirichlet_ne_zero_and_norm_div_le hqT hT hw).2)
      (fun x ↦ (him x).symm ▸ by positivity) hz]
  simp_rw [him]

/-- The measure `dx / |E(T, x)|²` is Poisson-finite. -/
private theorem isPoissonFinite_withDensity_inv_norm_sq (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) :
    IsPoissonFinite
      (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q t x‖ ^ 2)⁻¹) := by
  have hqt : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hq
  obtain ⟨-, hc⟩ := differentiableOn_and_continuousOn_div
    (differentiable_diracHermiteBiehlerDirichlet hqt).fun_neg
    (differentiable_diracHermiteBiehler hqt)
    fun w hw ↦ (diracHermiteBiehler_ne_zero_and_norm_div_le hq ht hw).1
  have him (x : ℝ) :
      (-diracHermiteBiehlerDirichlet q t x / diracHermiteBiehler q t x).im =
        (‖diracHermiteBiehler q t x‖ ^ 2)⁻¹ :=
    im_neg_div_diracHermiteBiehler_ofReal hq ht x
  have h := isPoissonFinite_withDensity_im_of_continuousOn hc (fun w hw ↦ by
      rw [neg_div, norm_neg]
      exact (diracHermiteBiehler_ne_zero_and_norm_div_le hq ht hw).2)
    (fun x ↦ (him x).symm ▸ by positivity)
  simpa only [him] using h

/-- The measure `dx / |E~(T, x)|²` is Poisson-finite. -/
private theorem isPoissonFinite_withDensity_inv_norm_sq_dirichlet (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) :
    IsPoissonFinite (volume.withDensity fun x : ℝ ↦
      ENNReal.ofReal (‖diracHermiteBiehlerDirichlet q t x‖ ^ 2)⁻¹) := by
  have hqt : IntegrableOn q (uIcc 0 t) := uIcc_of_le ht ▸ hq
  obtain ⟨-, hc⟩ := differentiableOn_and_continuousOn_div
    (differentiable_diracHermiteBiehler hqt) (differentiable_diracHermiteBiehlerDirichlet hqt)
    fun w hw ↦ (diracHermiteBiehlerDirichlet_ne_zero_and_norm_div_le hq ht hw).1
  have him (x : ℝ) :
      (diracHermiteBiehler q t x / diracHermiteBiehlerDirichlet q t x).im =
        (‖diracHermiteBiehlerDirichlet q t x‖ ^ 2)⁻¹ :=
    im_div_diracHermiteBiehlerDirichlet_ofReal hq ht x
  have h := isPoissonFinite_withDensity_im_of_continuousOn hc
    (fun w hw ↦ (diracHermiteBiehlerDirichlet_ne_zero_and_norm_div_le hq ht hw).2)
    (fun x ↦ (him x).symm ▸ by positivity)
  simpa only [him] using h

/-- **`μ_q = dx / |E(T, x)|²` for a compactly supported potential.** If `q` is locally integrable
on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then the Neumann
spectral measure is `dx / |E(T, x)|²`. -/
theorem diracSpectralMeasure_eq_withDensity_of_ae_eq_zero (hq : LocallyIntegrableOn q (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) :
    diracSpectralMeasure q =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹ :=
  (eq_diracSpectralMeasure_of_im_eq hq
    (isPoissonFinite_withDensity_inv_norm_sq (hq.integrableOn_Icc_of_Ici T) hT) (β := 0)
    fun z hz ↦ by rw [zero_mul, zero_add, im_diracWeylFunction_eq_of_ae_eq_zero hq hT h hz]).symm

/-- **`μ~_q = dx / |E~(T, x)|²` for a compactly supported potential.** If `q` is locally
integrable on `[0, ∞)` and vanishes almost everywhere on `(T, ∞)` for some `T ≥ 0`, then the
Dirichlet spectral measure is `dx / |E~(T, x)|²`. -/
theorem diracDirichletSpectralMeasure_eq_withDensity_of_ae_eq_zero
    (hq : LocallyIntegrableOn q (Ici 0)) {T : ℝ} (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) :
    diracDirichletSpectralMeasure q =
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (‖diracHermiteBiehlerDirichlet q T x‖ ^ 2)⁻¹ :=
  (eq_diracDirichletSpectralMeasure_of_im_eq hq
    (isPoissonFinite_withDensity_inv_norm_sq_dirichlet (hq.integrableOn_Icc_of_Ici T) hT)
    (β := 0) fun z hz ↦ by
      rw [zero_mul, zero_add, im_neg_inv_diracWeylFunction_eq_of_ae_eq_zero hq hT h hz]).symm

end TauCeti
