/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Relative Fisher information

For a measure `μ` on a real Hilbert space `F` and a function `h : F → ℝ`, the *relative Fisher
information* is

`I(h μ ‖ μ) = ∫⁻ x, ‖∇h(x)‖² / h(x) ∂μ`,

valued in `[0, ∞]`. For a positive differentiable probability density `h` against a measure `μ` that
is positive on nonempty open sets, it is the Fisher information of the law `h μ` relative to `μ`,
the second moment `∫ ‖∇ log h‖² d(h μ)` of the relative score
(`MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log`). In general the value
depends on `h`, not only on `h μ`: for `μ = δ₀` on `ℝ`, the densities `1` and `exp` give the same
law, with values `0` and `1`. For a probability measure `μ`, it is the right side of the logarithmic
Sobolev inequality written in divergence form, `KL(h μ ‖ μ) ≤ (C/2) I(h μ ‖ μ)`. For `μ = e^{-V} dx`
it is also, under suitable regularity assumptions, the rate at which the relative entropy with
respect to `μ` decays along the Langevin diffusion `dX = -∇V(X) dt + √2 dB` with unit diffusion
coefficient.

With `μ = volume` the definition is the location Fisher information of a Lebesgue density
(`MeasureTheory.Measure.relativeFisherInformation_volume`), but for a probability reference it is
a different object: the relative information of `μ` itself vanishes
(`MeasureTheory.Measure.relativeFisherInformation_const`), whereas the Fisher information of the
Lebesgue density of the one-dimensional standard Gaussian law is `1` (and `d` in dimension `d`).

As for the location Fisher information, the definition is meant for nonnegative differentiable
densities. A zero of such a density is a minimum, where the gradient vanishes, so the integrand is
`0` there.

## Main definitions

* `MeasureTheory.Measure.relativeFisherInformation μ h`: the relative Fisher information
  `∫⁻ ‖∇h‖² / h dμ`.

## Main results

* `MeasureTheory.Measure.relativeFisherInformation_eq_ofReal_integral`,
  `MeasureTheory.Measure.relativeFisherInformation_ne_top`: when `‖∇h‖² / h` is `μ`-integrable,
  the relative Fisher information is finite and, for `0 ≤ᵐ[μ] h`, equals
  `ENNReal.ofReal (∫ ‖∇h‖² / h dμ)`.
* `MeasureTheory.Measure.toReal_relativeFisherInformation`: for `0 ≤ᵐ[μ] h` with a.e. strongly
  measurable `‖∇h‖² / h`, `(μ.relativeFisherInformation h).toReal = ∫ ‖∇h‖² / h dμ`.
* `MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log`: for a
  differentiable `h`, the score form `I(h μ ‖ μ) = ∫⁻ ‖∇ log h‖² d(h μ)`.
* `MeasureTheory.Measure.relativeFisherInformation_sq`: for `f` differentiable and nonzero
  almost everywhere, `I(f² μ ‖ μ) = 4 ∫⁻ ‖∇f‖² dμ`, the form in which the logarithmic Sobolev
  inequality is usually stated.
* `TauCeti.locationFisherInformation_eq_lintegral_gradient_log`: the score form of the location
  Fisher information, the case `μ = volume`.

## References

* D. Bakry, I. Gentil, M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren **348**, Springer, 2014, Chapter 5 (the Fisher information
  `I_μ(f) = ∫ Γ(f)/f dμ`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

namespace MeasureTheory.Measure

section Measurable

variable [MeasurableSpace F]

/-- The **relative Fisher information** `I(h μ ‖ μ) = ∫⁻ ‖∇h(x)‖² / h(x) dμ` of a density `h`
against a measure `μ`, in `[0, ∞]`. It is meant for nonnegative differentiable densities: at a
zero of such a density, a minimum, the gradient vanishes and the integrand is `0`. For positive
differentiable densities it is the second moment of the relative score `∇ log h` against `h μ`
(`MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log`). On
non-differentiable or signed functions the junk values of `gradient` and of division make it
meaningless. -/
def relativeFisherInformation (μ : Measure F) (h : F → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖∇ h x‖ ^ 2 / h x) ∂μ

/-- The defining formula of the relative Fisher information. -/
theorem relativeFisherInformation_def (μ : Measure F) (h : F → ℝ) :
    μ.relativeFisherInformation h = ∫⁻ x, ENNReal.ofReal (‖∇ h x‖ ^ 2 / h x) ∂μ :=
  (rfl)

/-- A constant density has relative Fisher information `0`: a law has no information relative to
itself. -/
@[simp]
theorem relativeFisherInformation_const (μ : Measure F) (c : ℝ) :
    μ.relativeFisherInformation (fun _ ↦ c) = 0 := by
  simp [relativeFisherInformation_def]

/-- For an a.e. nonnegative function `h` with `μ`-integrable `‖∇h‖² / h`, the relative Fisher
information equals `ENNReal.ofReal (∫ ‖∇h‖² / h dμ)`. -/
theorem relativeFisherInformation_eq_ofReal_integral (μ : Measure F) {h : F → ℝ}
    (hh : 0 ≤ᵐ[μ] h) (hi : Integrable (fun x ↦ ‖∇ h x‖ ^ 2 / h x) μ) :
    μ.relativeFisherInformation h = ENNReal.ofReal (∫ x, ‖∇ h x‖ ^ 2 / h x ∂μ) := by
  rw [relativeFisherInformation_def,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (hh.mono fun _ hx ↦ div_nonneg (sq_nonneg _) hx)]

/-- If `‖∇h‖² / h` is `μ`-integrable, then the relative Fisher information `I(h μ ‖ μ)` is
finite. -/
theorem relativeFisherInformation_ne_top (μ : Measure F) {h : F → ℝ}
    (hi : Integrable (fun x ↦ ‖∇ h x‖ ^ 2 / h x) μ) :
    μ.relativeFisherInformation h ≠ ∞ :=
  ((lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _).trans_lt hi.2).ne

/-- For an a.e. nonnegative function `h` with a.e. strongly measurable `‖∇h‖² / h`, the
real-valued relative Fisher information equals `∫ ‖∇h‖² / h dμ`. -/
theorem toReal_relativeFisherInformation (μ : Measure F) {h : F → ℝ}
    (hh : 0 ≤ᵐ[μ] h) (hm : AEStronglyMeasurable (fun x ↦ ‖∇ h x‖ ^ 2 / h x) μ) :
    (μ.relativeFisherInformation h).toReal = ∫ x, ‖∇ h x‖ ^ 2 / h x ∂μ := by
  rw [relativeFisherInformation_def]
  exact (integral_eq_lintegral_of_nonneg_ae
    (hh.mono fun _ hx ↦ div_nonneg (sq_nonneg _) hx) hm).symm

/-- **The score form of the relative Fisher information.** For a differentiable `h`, the relative
Fisher information is the second moment of the relative score `∇ log h` against `h μ`:
`I(h μ ‖ μ) = ∫⁻ ‖∇ log h‖² d(h μ)`. Where `h ≤ 0` both integrands vanish, so no positivity is
needed. -/
theorem relativeFisherInformation_eq_lintegral_gradient_log [OpensMeasurableSpace F]
    (μ : Measure F) {h : F → ℝ} (hh : Differentiable ℝ h) :
    μ.relativeFisherInformation h =
      ∫⁻ x, ‖∇ (fun y ↦ Real.log (h y)) x‖ₑ ^ 2 ∂μ.withDensity fun x ↦ ENNReal.ofReal (h x) := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hh.continuous.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    relativeFisherInformation_def]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply]
  rcases le_or_gt (h x) 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, zero_mul,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx)]
  have hlog : HasGradientAt (fun y ↦ Real.log (h y)) ((h x)⁻¹ • ∇ h x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hh x).hasGradientAt.hasFDerivAt.log hx.ne'
  rw [hlog.gradient, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul hx.le, norm_smul, norm_inv, Real.norm_of_nonneg hx.le]
  congr 1
  field_simp

/-- **The relative Fisher information of a square.** If `f` is differentiable and nonzero
`μ`-almost everywhere, then `I(f² μ ‖ μ) = 4 ∫⁻ ‖∇f‖² dμ`. This is the form in which, for a
probability measure `μ`, the logarithmic Sobolev inequality `Ent_μ(f²) ≤ 2C ∫ ‖∇f‖² dμ` reads
`KL(f² μ ‖ μ) ≤ (C/2) I(f² μ ‖ μ)` when `∫ f² dμ = 1`. -/
theorem relativeFisherInformation_sq (μ : Measure F) {f : F → ℝ}
    (hf : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x) (hf0 : ∀ᵐ x ∂μ, f x ≠ 0) :
    μ.relativeFisherInformation (fun x ↦ f x ^ 2) = 4 * ∫⁻ x, ‖∇ f x‖ₑ ^ 2 ∂μ := by
  rw [relativeFisherInformation_def, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hf, hf0] with x hfx hx
  have hg : HasGradientAt (fun x ↦ f x ^ 2) ((2 * f x) • ∇ f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    convert HasFDerivAt.pow hfx.hasFDerivAt 2 using 2
    simp
  -- Pass to real numbers, then normalise the gradient of the square.
  rw [hg.gradient, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

end Measurable

/-- Against Lebesgue measure (or any reference measure `volume`), the relative Fisher information
is the location Fisher information `J(p) = ∫⁻ ‖∇p‖² / p`. -/
theorem relativeFisherInformation_volume [MeasureSpace F] (p : F → ℝ) :
    (volume : Measure F).relativeFisherInformation p = TauCeti.locationFisherInformation p := by
  rw [relativeFisherInformation_def, TauCeti.locationFisherInformation_def]

end MeasureTheory.Measure

namespace TauCeti

/-- **The score form of the Fisher information.** For a differentiable `p`, the Fisher information
is the second moment of the score `∇ log p` against the measure with density `p`:
`J(p) = ∫⁻ ‖∇ log p‖² p`. Where `p ≤ 0` both integrands vanish, so no positivity is needed. This is
`MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log` for the reference
measure `volume`. -/
theorem locationFisherInformation_eq_lintegral_gradient_log [MeasureSpace F]
    [OpensMeasurableSpace F] {p : F → ℝ} (hp : Differentiable ℝ p) :
    locationFisherInformation p =
      ∫⁻ y, ‖∇ (fun y ↦ Real.log (p y)) y‖ₑ ^ 2
        ∂volume.withDensity fun y ↦ ENNReal.ofReal (p y) := by
  rw [← Measure.relativeFisherInformation_volume]
  exact Measure.relativeFisherInformation_eq_lintegral_gradient_log volume hp

end TauCeti
