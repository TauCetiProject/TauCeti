/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Isometry
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.CompactSupport

/-!
# Checks for the isometric embedding into `L²` of the spectral measure of a Dirac system

For `F ∈ PW_t` the squared norm of `F` in `L²(μ_q)` is `‖F‖²_{B(E(t,·))}`
(`TauCeti.integral_norm_sq_diracSpectralMeasure`), and `μ_q` is the only Poisson-finite measure with
this property for all `t > 0` (`TauCeti.eq_diracSpectralMeasure_iff`).

* **Free case.** For the zero potential the spectral measure is Lebesgue measure, and the identity
  says that the norm of `B(E(t, ·))` is the norm of `L²(ℝ)`
  (`TauCeti.Examples.SpectralMeasureIsometry.deBrangesNorm_zero_potential`).
* **Compact support.** If `q` vanishes on `(T, ∞)`, then `μ_q = dx / |E(T, x)|²`, and the identity
  compares the weight at time `T` with the de Branges norm at any time `t`
  (`TauCeti.Examples.SpectralMeasureIsometry.eLpNorm_withDensity_eq_of_ae_eq_zero`). For `t = T` it
  is the formula for the de Branges norm on the real line, and for `t < T` it is the isometric
  chain.
* **The normalization is forced.** In the free case the measure `2 dx` gives twice the squared norm
  (`TauCeti.Examples.SpectralMeasureIsometry.integral_norm_sq_two_smul_volume`), so it does not
  have the property (`TauCeti.Examples.SpectralMeasureIsometry.not_forall_two_smul_volume`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.SpectralMeasureIsometry

variable {t : ℝ} {F : ℂ → ℂ}

/-- **Free case.** For the zero potential the norm of `B(E(t, ·))` is the norm of `L²(ℝ)`. -/
theorem deBrangesNorm_zero_potential (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht) :
    deBrangesNorm (diracHermiteBiehler 0 t) F = (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal := by
  have h := eLpNorm_diracSpectralMeasure (q := 0) locallyIntegrableOn_zero ht hF
  rw [diracSpectralMeasure_zero_potential] at h
  rw [h, ENNReal.toReal_ofReal (deBrangesNorm_nonneg _ _)]

/-- **Compact support.** If `q` vanishes almost everywhere on `(T, ∞)`, then the norm of
`F ∈ PW_t` in `L²(dx / |E(T, x)|²)` is `‖F‖_{B(E(t,·))}`, for every `t ≥ 0`. -/
theorem eLpNorm_withDensity_eq_of_ae_eq_zero {q : ℝ → ℂ} (hq : LocallyIntegrableOn q (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ᵐ u, u ∈ Ioi T → q u = 0) (ht : 0 ≤ t)
    (hF : F ∈ paleyWienerSpace t ht) :
    eLpNorm (fun x : ℝ ↦ F x) 2
        (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (‖diracHermiteBiehler q T x‖ ^ 2)⁻¹) =
      ENNReal.ofReal (deBrangesNorm (diracHermiteBiehler q t) F) := by
  rw [← diracSpectralMeasure_eq_withDensity_of_ae_eq_zero hq hT h,
    eLpNorm_diracSpectralMeasure hq ht hF]

/-- In the free case, integration against `2 dx` gives twice the squared de Branges norm. -/
theorem integral_norm_sq_two_smul_volume (ht : 0 ≤ t) (hF : F ∈ paleyWienerSpace t ht) :
    ∫ x : ℝ, ‖F x‖ ^ 2 ∂((2 : ℝ≥0∞) • volume) =
      2 * deBrangesNorm (diracHermiteBiehler 0 t) F ^ 2 := by
  rw [integral_smul_measure,
    ← integral_norm_sq_diracSpectralMeasure (q := 0) locallyIntegrableOn_zero ht hF,
    diracSpectralMeasure_zero_potential, ENNReal.toReal_ofNat, smul_eq_mul]

/-- **The normalization is forced.** The measure `2 dx` does not have the property which
characterizes the spectral measure of the zero potential. -/
theorem not_forall_two_smul_volume :
    ¬ ∀ (t : ℝ) (ht : 0 < t), ∀ F ∈ paleyWienerSpace t ht.le,
      ∫ x : ℝ, ‖F x‖ ^ 2 ∂((2 : ℝ≥0∞) • volume) =
        deBrangesNorm (diracHermiteBiehler 0 t) F ^ 2 := by
  intro h
  have h2 := (eq_diracSpectralMeasure_iff (q := 0) locallyIntegrableOn_zero).2
    ⟨isPoissonFinite_volume.smul_measure ENNReal.ofNat_ne_top, h⟩
  rw [diracSpectralMeasure_zero_potential] at h2
  simpa using congrArg (fun μ : Measure ℝ ↦ μ (Icc 0 1)) h2

end TauCeti.Examples.SpectralMeasureIsometry
