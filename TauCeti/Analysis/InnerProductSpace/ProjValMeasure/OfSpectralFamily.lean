/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralFamily
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The diagonal Lebesgue–Stieltjes measures of a spectral family

This file starts the inverse construction, from a spectral family `E` (`TauCeti.SpectralFamily`)
to a projection-valued measure, with its scalar part. Increasing projections satisfy
`E(s) E(t) = E(s)` for `s ≤ t` (`TauCeti.SpectralFamily.mul_eq_left_of_le`), so `t ↦ ‖E(t) ξ‖²` is
increasing; it is right-continuous, hence a Stieltjes function (`TauCeti.SpectralFamily.stieltjes`).
Its Lebesgue–Stieltjes measure is the **diagonal measure** `μ_ξ` of `E`
(`TauCeti.SpectralFamily.diag`), with

* `μ_ξ((a, b]) = ‖E(b) ξ‖² - ‖E(a) ξ‖²` (`TauCeti.SpectralFamily.diag_Ioc`),
* `μ_ξ((-∞, t]) = ‖E(t) ξ‖²` (`TauCeti.SpectralFamily.diag_Iic`),
* total mass `‖ξ‖²` (`TauCeti.SpectralFamily.diag_univ`, `TauCeti.SpectralFamily.diag_real_univ`).

For the spectral family `E(t) = P((-∞, t])` of a projection-valued measure `P` on `ℝ`
(`TauCeti.ProjValMeasure.spectralFamily`) these are the diagonal measures of `P`
(`TauCeti.ProjValMeasure.diag_spectralFamily`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2009, §3.1, equation (3.14) and the
  inverse construction on p. 89.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

namespace SpectralFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (E : SpectralFamily H)

/-- The **diagonal Stieltjes function** `t ↦ ‖E(t) ξ‖²` of a spectral family. -/
noncomputable def stieltjes (ξ : H) : StieltjesFunction ℝ where
  toFun t := ‖E t ξ‖ ^ 2
  mono' := E.monotone_norm_sq_apply ξ
  right_continuous' t := continuousWithinAt_Ioi_iff_Ici.1 <|
    ((continuous_norm.tendsto _).pow 2).comp (E.tendsto_nhdsGT t ξ)

/-- The diagonal Stieltjes function at `t` is `‖E(t) ξ‖²`. -/
@[simp]
theorem stieltjes_apply (ξ : H) (t : ℝ) : E.stieltjes ξ t = ‖E t ξ‖ ^ 2 :=
  (rfl)

/-- The diagonal Stieltjes function is `t ↦ ‖E(t) ξ‖²`. -/
theorem coe_stieltjes (ξ : H) : ⇑(E.stieltjes ξ) = fun t ↦ ‖E t ξ‖ ^ 2 :=
  funext (E.stieltjes_apply ξ)

/-- The diagonal Stieltjes function tends to `0` at `-∞`. -/
theorem tendsto_stieltjes_atBot (ξ : H) : Tendsto (E.stieltjes ξ) atBot (𝓝 0) := by
  rw [coe_stieltjes]
  simpa [Function.comp_def] using ((continuous_norm.tendsto (0 : H)).pow 2).comp (E.tendsto_atBot ξ)

/-- The diagonal Stieltjes function tends to `‖ξ‖²` at `+∞`. -/
theorem tendsto_stieltjes_atTop (ξ : H) : Tendsto (E.stieltjes ξ) atTop (𝓝 (‖ξ‖ ^ 2)) := by
  rw [coe_stieltjes]
  exact ((continuous_norm.tendsto _).pow 2).comp (E.tendsto_atTop ξ)

/-- The **diagonal measure** `μ_ξ` of a spectral family: the Lebesgue–Stieltjes measure of
`t ↦ ‖E(t) ξ‖²`. -/
noncomputable def diag (ξ : H) : Measure ℝ :=
  (E.stieltjes ξ).measure

/-- The diagonal measure `μ_ξ` is the Lebesgue–Stieltjes measure of `t ↦ ‖E(t) ξ‖²`. -/
theorem diag_def (ξ : H) : E.diag ξ = (E.stieltjes ξ).measure :=
  (rfl)

/-- `μ_ξ((a, b]) = ‖E(b) ξ‖² - ‖E(a) ξ‖²`. -/
@[simp]
theorem diag_Ioc (ξ : H) (a b : ℝ) :
    E.diag ξ (Ioc a b) = ENNReal.ofReal (‖E b ξ‖ ^ 2 - ‖E a ξ‖ ^ 2) :=
  (E.stieltjes ξ).measure_Ioc a b

/-- `μ_ξ((-∞, t]) = ‖E(t) ξ‖²`. -/
@[simp]
theorem diag_Iic (ξ : H) (t : ℝ) : E.diag ξ (Iic t) = ‖E t ξ‖ₑ ^ 2 := by
  rw [diag_def, (E.stieltjes ξ).measure_Iic (E.tendsto_stieltjes_atBot ξ), stieltjes_apply,
    sub_zero, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The total mass of the diagonal measure `μ_ξ` as a real number is `‖ξ‖²`. -/
@[simp]
theorem diag_real_univ (ξ : H) : (E.diag ξ).real univ = ‖ξ‖ ^ 2 := by
  rw [measureReal_def, diag_def, (E.stieltjes ξ).measure_univ (E.tendsto_stieltjes_atBot ξ)
    (E.tendsto_stieltjes_atTop ξ), sub_zero, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The diagonal measure `μ_ξ` has total mass `‖ξ‖²`. -/
@[simp]
theorem diag_univ (ξ : H) : E.diag ξ univ = ‖ξ‖ₑ ^ 2 := by
  rw [diag_def, (E.stieltjes ξ).measure_univ (E.tendsto_stieltjes_atBot ξ)
    (E.tendsto_stieltjes_atTop ξ), sub_zero, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

instance instIsFiniteMeasureDiag (ξ : H) : IsFiniteMeasure (E.diag ξ) :=
  ⟨by simp⟩

end SpectralFamily

namespace ProjValMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure ℝ H)

/-- The diagonal measures of the spectral family of `P` are the diagonal measures of `P`. -/
@[simp]
theorem diag_spectralFamily (ξ : H) : P.spectralFamily.diag ξ = P.diag ξ := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [SpectralFamily.diag_Iic, spectralFamily_apply, P.enorm_sq_proj_apply]

end ProjValMeasure

end TauCeti
