/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Relative Fisher information

For a measure `μ` on a real inner product space `F` and a function `h : F → ℝ`, the *relative
Fisher information* is

`I(h μ ‖ μ) = ∫⁻ x, ‖∇h(x)‖² / h(x) ∂μ`,

valued in `[0, ∞]`. For a positive differentiable probability density `h` against `μ`, it is the
Fisher information of the law `h μ` relative to `μ`, the second moment `∫ ‖∇ log h‖² d(h μ)` of
the relative score. It is the right side of the logarithmic Sobolev inequality written in
divergence form, `KL(h μ ‖ μ) ≤ (C/2) I(h μ ‖ μ)`, and the rate at which the relative entropy
decays along the Fokker–Planck flow whose stationary law is `μ`.

With `μ = volume` the definition has the body of the location Fisher information of a Lebesgue
density (`TauCeti.relativeFisherInformation_volume`), but for a probability reference it is a
different object: the relative information of `μ` itself vanishes
(`TauCeti.relativeFisherInformation_const`), whereas the Fisher information of the Lebesgue density
of the standard Gaussian law is `1`.

As for the location Fisher information, the definition is meant for positive differentiable
densities; at a point where `h = 0` the integrand is `0` by the convention `a / 0 = 0`.

## Main definitions

* `TauCeti.relativeFisherInformation μ h`: the relative Fisher information `∫⁻ ‖∇h‖² / h dμ`.

## Main results

* `TauCeti.relativeFisherInformation_sq`: for a differentiable `f` without zeros,
  `I(f² μ ‖ μ) = 4 ∫⁻ ‖∇f‖² dμ`, the form in which the logarithmic Sobolev inequality is usually
  stated.

## References

* D. Bakry, I. Gentil, M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren **348**, Springer, 2014, Chapter 5 (the Fisher information
  `I_μ(f) = ∫ Γ(f)/f dμ`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Gradient

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

section Measurable

variable [MeasurableSpace F]

/-- The **relative Fisher information** `I(h μ ‖ μ) = ∫⁻ ‖∇h(x)‖² / h(x) dμ` of a density `h`
against a measure `μ`, in `[0, ∞]`. It is meant for positive differentiable densities, for which it
is the second moment of the relative score `∇ log h` against `h μ`; on other functions the junk
values of `gradient` and of division make it meaningless. -/
def relativeFisherInformation (μ : Measure F) (h : F → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖∇ h x‖ ^ 2 / h x) ∂μ

/-- The defining formula of the relative Fisher information. -/
theorem relativeFisherInformation_def (μ : Measure F) (h : F → ℝ) :
    relativeFisherInformation μ h = ∫⁻ x, ENNReal.ofReal (‖∇ h x‖ ^ 2 / h x) ∂μ :=
  (rfl)

/-- A constant density has relative Fisher information `0`: a law has no information relative to
itself. -/
@[simp]
theorem relativeFisherInformation_const (μ : Measure F) (c : ℝ) :
    relativeFisherInformation μ (fun _ ↦ c) = 0 := by
  simp [relativeFisherInformation_def]

/-- **The relative Fisher information of a square.** For a differentiable `f` without zeros,
`I(f² μ ‖ μ) = 4 ∫⁻ ‖∇f‖² dμ`. This is the form in which the logarithmic Sobolev inequality
`Ent_μ(f²) ≤ 2C ∫ ‖∇f‖² dμ` reads `KL(f² μ ‖ μ) ≤ (C/2) I(f² μ ‖ μ)` when `∫ f² dμ = 1`. -/
theorem relativeFisherInformation_sq {f : F → ℝ} (hf : Differentiable ℝ f)
    (hf0 : ∀ x, f x ≠ 0) (μ : Measure F) :
    relativeFisherInformation μ (fun x ↦ f x ^ 2) = 4 * ∫⁻ x, ‖∇ f x‖ₑ ^ 2 ∂μ := by
  rw [relativeFisherInformation_def, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_congr fun x ↦ ?_
  have hg : HasGradientAt (fun x ↦ f x ^ 2) ((2 * f x) • ∇ f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    convert HasFDerivAt.pow (hf x).hasFDerivAt 2 using 2
    simp
  rw [hg.gradient, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), norm_smul, Real.norm_eq_abs,
    abs_mul, mul_pow, mul_pow, sq_abs, sq_abs]
  congr 1
  have := hf0 x
  field_simp
  ring

end Measurable

/-- Against Lebesgue measure (or any reference measure `volume`), the relative Fisher information
has the body of the location Fisher information `J(p) = ∫⁻ ‖∇p‖² / p`. -/
theorem relativeFisherInformation_volume [MeasureSpace F] (p : F → ℝ) :
    relativeFisherInformation volume p = locationFisherInformation p := by
  rw [relativeFisherInformation_def, locationFisherInformation_def]

end TauCeti
