/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Szego
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Constant

/-!
# Checks for the Szegő condition of a Dirac potential

* **Free case.** For the zero potential the spectral measure is Lebesgue measure, `w = 1`, and the
  inequality `∫ log w dΠ ≥ -2π log 2` reads `0 ≥ -2π log 2`
  (`integral_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure_zero_potential`).
* **Square-integrability is needed.** For a constant potential `q = c ≠ 0` the Weyl function is
  `m(z) = (z + Im c) / (Re c + √(|c|² - z²))` (`TauCeti.diracWeylFunction_const`), which extends
  continuously, with real values, to `(-|c|, |c|) \ {Im c, -Im c}`. Hence `w = 0` almost everywhere
  on `(-|c|, |c|)` (`TauCeti.ae_rnDeriv_diracSpectralMeasure_const_eq_zero`), and `w` is not
  positive almost everywhere (`not_ae_pos_rnDeriv_diracSpectralMeasure_const`). For real `c` the
  Weyl function is `z / (c + √(c² - z²))`.
-/

public section

open MeasureTheory Set

namespace TauCeti.Examples.DiracSzego

/-- For the zero potential, with `w` the density of the Neumann spectral measure,
`∫ log w dx / (1 + x²) = 0`. -/
theorem integral_upperHalfPlanePoissonMeasure_log_rnDeriv_diracSpectralMeasure_zero_potential :
    ∫ x, Real.log ((diracSpectralMeasure 0).rnDeriv volume x).toReal
      ∂upperHalfPlanePoissonMeasure = 0 := by
  rw [diracSpectralMeasure_zero_potential]
  refine integral_eq_zero_of_ae (upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le ?_)
  filter_upwards [Measure.rnDeriv_self (volume : Measure ℝ)] with x hx
  simp [hx]

/-- For a constant potential `q = c ≠ 0`, which is not square-integrable, the density of the
Neumann spectral measure is not positive almost everywhere: the Szegő condition fails without
square-integrability. -/
theorem not_ae_pos_rnDeriv_diracSpectralMeasure_const {c : ℂ} (hc : c ≠ 0) :
    ¬ ∀ᵐ x, 0 < ((diracSpectralMeasure fun _ ↦ c).rnDeriv volume x).toReal := fun h ↦ by
  have h0 : ∀ᵐ x : ℝ, x ∉ Ioo (-‖c‖) ‖c‖ := by
    filter_upwards [h, ae_rnDeriv_diracSpectralMeasure_const_eq_zero c] with x hx hx' hxc
    exact hx.ne' (hx' (abs_lt.2 hxc))
  rw [← measure_eq_zero_iff_ae_notMem, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith [norm_pos_iff.2 hc]

end TauCeti.Examples.DiracSzego
