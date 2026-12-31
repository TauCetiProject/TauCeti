/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# The Poisson semigroup on integrable circle functions

Poisson dilation multiplies the Fourier coefficient of frequency `n` by
`ρ ^ |n|`, for all integrable complex Banach-valued data. Composing radii `ρ` and `σ`
therefore gives radius `ρ * σ`. This semigroup law extends to arbitrary real Banach
spaces. With radii `exp (-t)`, it evolves data in logarithmic Sobolev and
hypercontractive estimates. The identity radius is included, with equality of
actual representatives.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates
  on the circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public noncomputable section

open MeasureTheory ContinuousLinearMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem poissonDilation_poissonDilation_complex {ρ σ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {f : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle) :
    poissonDilation ρ (poissonDilation σ f) = poissonDilation (ρ * σ) f := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hρlt := lt_of_le_of_ne hρ1 hρ
  have hmul0 := mul_nonneg hρ0 hσ0
  have hmul1 : ρ * σ < 1 := (mul_le_mul_of_nonneg_left hσ1 hρ0).trans_lt (by simpa using hρlt)
  have hpf : Integrable (poissonDilation σ f) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp (memLp_poissonDilation hσ0 hσ1
      (memLp_one_iff_integrable.mpr hf) le_rfl)
  have hppf : Integrable (poissonDilation ρ (poissonDilation σ f)) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp (memLp_poissonDilation hρ0 hρ1
      (memLp_one_iff_integrable.mpr hpf) le_rfl)
  have hpmf : Integrable (poissonDilation (ρ * σ) f) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp (memLp_poissonDilation hmul0 hmul1.le
      (memLp_one_iff_integrable.mpr hf) le_rfl)
  apply Measure.eq_of_ae_eq (μ := AddCircle.haarAddCircle) _
    (continuous_poissonDilation hρ0 hρlt hpf)
    (continuous_poissonDilation hmul0 hmul1 hf)
  apply hppf.ae_eq_of_forall_fourierCoeff_eq hpmf
  intro n
  rw [fourierCoeff_poissonDilation hρ0 hρ1 hpf,
    fourierCoeff_poissonDilation hσ0 hσ1 hf,
    fourierCoeff_poissonDilation hmul0 hmul1.le hf,
    smul_smul, Complex.ofReal_mul, mul_pow]

/-- Composing two Poisson dilations multiplies their radii, for integrable data in
any real Banach space. Complex Banach spaces use their real scalar action.
Equality holds pointwise, including when either radius is one. -/
@[simp] theorem poissonDilation_poissonDilation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ρ σ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {f : UnitAddCircle → F} (hf : Integrable f AddCircle.haarAddCircle) :
    poissonDilation ρ (poissonDilation σ f) = poissonDilation (ρ * σ) f := by
  have hpf : Integrable (poissonDilation σ f) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp (memLp_poissonDilation hσ0 hσ1
      (memLp_one_iff_integrable.mpr hf) le_rfl)
  have hmul0 := mul_nonneg hρ0 hσ0
  have hmul1 : ρ * σ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hρ1 hσ0).trans (by simpa using hσ1)
  ext x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro L
  let C := Complex.ofRealCLM.comp L
  have h := poissonDilation_poissonDilation_complex (f := C ∘ f) hρ0 hρ1 hσ0 hσ1
    (C.integrable_comp hf)
  rw [C.poissonDilation_comp hσ0 hσ1 hf, C.poissonDilation_comp hρ0 hρ1 hpf,
    C.poissonDilation_comp hmul0 hmul1 hf] at h
  apply Complex.ofReal_injective
  simpa only [Function.comp_apply, C, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply] using congrFun h x

end TauCeti
