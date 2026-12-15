/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Plancherel's theorem after a substitution of the frequency variable

Let `Ψ : ℝ → ℝ` be injective and differentiable with derivative `Ψ'`, and let `g : ℝ → F` be
integrable, with values in a complex Hilbert space. The oscillatory integral

`u(t) = ∫ 𝐞(t Ψ(ξ)) g(ξ) dξ`

is a Fourier integral in disguise: the substitution `η = Ψ(ξ)` turns it into the Fourier integral
of `η ↦ g(Ψ⁻¹ η) / |Ψ'(Ψ⁻¹ η)|`, extended by zero off the range of `Ψ`. Plancherel's theorem in
`t` then gives

`∫ ‖u(t)‖² dt = ∫ ‖g(ξ)‖² / |Ψ'(ξ)| dξ`

whenever the right-hand side is finite (`TauCeti.lintegral_eNorm_integral_fourierChar_mul_smul_sq`).
Finiteness forces `g` to vanish almost everywhere on the critical set `{Ψ' = 0}`, which the
substitution does not see.

For a dispersive group `U(t)` on the line with symbol `exp(i t φ(2πξ))`, the choice
`Ψ(ξ) = φ(2πξ) / (2π)` and `g(ξ) = 𝐞(x ξ) 𝓕f(ξ)` makes `u(t) = U(t) f (x)`, and the identity is the
sharp smoothing identity `∫ |U(t) f (x)|² dt = ∫ |𝓕f(ξ)|² / |φ'(2πξ)| dξ` of Kenig, Ponce and
Vega, at every point `x`. For the Airy group it gives Kato's smoothing identity for the
Korteweg–de Vries equation.

## Main statements

* `TauCeti.lintegral_eNorm_integral_fourierChar_mul_smul_sq`: Plancherel's theorem in `t` for
  `∫ 𝐞(t Ψ(ξ)) g(ξ) dξ`.

## References

* C. E. Kenig, G. Ponce, L. Vega, *Oscillatory integrals and regularity of dispersive equations*,
  Indiana Univ. Math. J. 40 (1991), Theorem 4.1 and identity (4.4).
-/

public section

open MeasureTheory Set
open scoped ENNReal FourierTransform Real

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {Ψ Ψ' : ℝ → ℝ} {g : ℝ → F}

/-- The function `η ↦ g(ξ) / |Ψ'(ξ)|` at `η = -Ψ(ξ)`, extended by zero off the range of `-Ψ`. Its
Fourier integral at `t` is `∫ 𝐞(t Ψ(ξ)) g(ξ) dξ` (`fourier_substitutionTransport`). -/
private noncomputable def substitutionTransport (Ψ Ψ' : ℝ → ℝ) (g : ℝ → F) : ℝ → F :=
  Function.extend (fun ξ ↦ -Ψ ξ) (fun ξ ↦ |Ψ' ξ|⁻¹ • g ξ) 0

private theorem injective_neg_comp (hinj : Function.Injective Ψ) :
    Function.Injective fun ξ ↦ -Ψ ξ :=
  fun _ _ h ↦ hinj (neg_inj.1 h)

private theorem hasDerivWithinAt_neg_comp (hΨ : ∀ ξ, HasDerivAt Ψ (Ψ' ξ) ξ) :
    ∀ ξ ∈ (univ : Set ℝ), HasDerivWithinAt (fun ξ ↦ -Ψ ξ) (-Ψ' ξ) univ ξ :=
  fun ξ _ ↦ (hΨ ξ).neg.hasDerivWithinAt

private theorem substitutionTransport_eq_zero {η : ℝ}
    (hη : η ∉ (fun ξ ↦ -Ψ ξ) '' univ) : substitutionTransport Ψ Ψ' g η = 0 := by
  rw [substitutionTransport, Function.extend_apply' _ _ _ (by simpa using hη), Pi.zero_apply]

omit [InnerProductSpace ℂ F] in
/-- If `∫ ‖g‖² / |Ψ'|` is finite, then `g` vanishes almost everywhere on the critical set
`{Ψ' = 0}`. -/
private theorem ae_eq_zero_of_deriv_eq_zero (hΨ : ∀ ξ, HasDerivAt Ψ (Ψ' ξ) ξ)
    (hg : AEStronglyMeasurable g) (hfin : ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ ≠ ∞) :
    ∀ᵐ ξ, Ψ' ξ = 0 → g ξ = 0 := by
  have hΨ'm : Measurable Ψ' := by
    rw [show Ψ' = deriv Ψ from funext fun ξ ↦ (hΨ ξ).deriv.symm]
    exact measurable_deriv Ψ
  have hm : AEMeasurable fun ξ ↦ ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ :=
    (hg.eNorm.pow_const 2).div hΨ'm.eNorm.aemeasurable
  filter_upwards [ae_lt_top' hm hfin] with ξ hξ h0
  by_contra hne
  rw [h0, eNorm_zero, ENNReal.div_zero (pow_ne_zero 2 (eNorm_ne_zero.2 hne))] at hξ
  exact lt_irrefl _ hξ

/-- Where `g` vanishes on the critical set of `Ψ`, multiplying the transported function back by
the Jacobian `|Ψ'|` recovers `g`. -/
private theorem abs_smul_substitutionTransport (hinj : Function.Injective Ψ)
    (h0 : ∀ᵐ ξ, Ψ' ξ = 0 → g ξ = 0) :
    ∀ᵐ ξ, |Ψ' ξ| • substitutionTransport Ψ Ψ' g (-Ψ ξ) = g ξ := by
  filter_upwards [h0] with ξ hξ
  by_cases ha : Ψ' ξ = 0
  · rw [ha, abs_zero, zero_smul, hξ ha]
  · rw [substitutionTransport, (injective_neg_comp hinj).extend_apply,
      smul_inv_smul₀ (abs_ne_zero.2 ha)]

private theorem integrable_substitutionTransport (hΨ : ∀ ξ, HasDerivAt Ψ (Ψ' ξ) ξ)
    (hinj : Function.Injective Ψ) (h0 : ∀ᵐ ξ, Ψ' ξ = 0 → g ξ = 0) (hg : Integrable g) :
    Integrable (substitutionTransport Ψ Ψ' g) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ fun η hη ↦
    substitutionTransport_eq_zero hη
  refine (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (hasDerivWithinAt_neg_comp hΨ) (injective_neg_comp hinj).injOn _).2 ?_
  rw [integrableOn_univ]
  refine hg.congr ?_
  filter_upwards [abs_smul_substitutionTransport (g := g) hinj h0] with ξ hξ
  rw [abs_neg, hξ]

/-- `|a| ‖|a|⁻¹ v‖² = ‖v‖² / |a|`, provided `v = 0` when `a = 0`. -/
private theorem ofReal_abs_mul_eNorm_inv_abs_smul_sq {a : ℝ} {v : F} (h : a = 0 → v = 0) :
    ENNReal.ofReal |a| * ‖|a|⁻¹ • v‖ₑ ^ 2 = ‖v‖ₑ ^ 2 / ‖a‖ₑ := by
  by_cases ha : a = 0
  · simp [ha, h ha]
  have hA : ‖a‖ₑ ≠ 0 := eNorm_ne_zero.2 ha
  have hA' : ‖a‖ₑ ≠ ∞ := eNorm_ne_top
  rw [eNorm_smul, ← Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs (|a|⁻¹), abs_inv,
    abs_abs, ENNReal.ofReal_inv_of_pos (abs_pos.2 ha), ← Real.eNorm_eq_ofReal_abs, mul_pow,
    ← mul_assoc, sq, ← mul_assoc, ENNReal.mul_inv_cancel hA hA', one_mul, ENNReal.div_eq_inv_mul]

/-- The square integral of the transported function is the weighted square integral of `g`. -/
private theorem lintegral_eNorm_substitutionTransport_sq (hΨ : ∀ ξ, HasDerivAt Ψ (Ψ' ξ) ξ)
    (hinj : Function.Injective Ψ) (h0 : ∀ᵐ ξ, Ψ' ξ = 0 → g ξ = 0) :
    ∫⁻ η, ‖substitutionTransport Ψ Ψ' g η‖ₑ ^ 2 = ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ := by
  rw [← setLIntegral_eq_of_support_subset (s := (fun ξ ↦ -Ψ ξ) '' univ) fun η hη ↦
      by_contra fun h ↦ hη <| by simp [substitutionTransport_eq_zero h],
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (hasDerivWithinAt_neg_comp hΨ) (injective_neg_comp hinj).injOn, setLIntegral_univ]
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ξ hξ
  rw [abs_neg, substitutionTransport, (injective_neg_comp hinj).extend_apply,
    ofReal_abs_mul_eNorm_inv_abs_smul_sq hξ]

/-- The Fourier integral of the transported function at `t` is `∫ 𝐞(t Ψ(ξ)) g(ξ) dξ`. -/
private theorem fourier_substitutionTransport (hΨ : ∀ ξ, HasDerivAt Ψ (Ψ' ξ) ξ)
    (hinj : Function.Injective Ψ) (h0 : ∀ᵐ ξ, Ψ' ξ = 0 → g ξ = 0) (t : ℝ) :
    𝓕 (substitutionTransport Ψ Ψ' g) t = ∫ ξ, 𝐞 (t * Ψ ξ) • g ξ := by
  rw [Real.fourier_real_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (fun ξ ↦ -Ψ ξ) '' univ) fun η hη ↦ by
        rw [substitutionTransport_eq_zero hη, smul_zero],
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (hasDerivWithinAt_neg_comp hΨ) (injective_neg_comp hinj).injOn, setIntegral_univ]
  refine integral_congr_ae ?_
  filter_upwards [abs_smul_substitutionTransport (g := g) hinj h0] with ξ hξ
  rw [abs_neg, smul_comm, hξ, neg_mul, neg_neg, mul_comm]

/-- **Plancherel's theorem after a substitution of the frequency variable.** If `Ψ : ℝ → ℝ` is
injective and differentiable with derivative `Ψ'`, and `g` is integrable with
`∫ ‖g‖² / |Ψ'| < ∞`, then

`∫ ‖∫ 𝐞(t Ψ(ξ)) g(ξ) dξ‖² dt = ∫ ‖g(ξ)‖² / |Ψ'(ξ)| dξ`.

For the symbol `exp(i t φ(2πξ))` of a dispersive group on the line, `Ψ(ξ) = φ(2πξ) / (2π)` has
`Ψ'(ξ) = φ'(2πξ)`, and this is the smoothing identity of Kenig, Ponce and Vega. -/
theorem lintegral_eNorm_integral_fourierChar_mul_smul_sq [CompleteSpace F]
    (hΨ : ∀ ξ, HasDerivAt Ψ (Ψ' ξ) ξ)
    (hinj : Function.Injective Ψ) (hg : Integrable g)
    (hfin : ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ ≠ ∞) :
    ∫⁻ t, ‖∫ ξ, 𝐞 (t * Ψ ξ) • g ξ‖ₑ ^ 2 = ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ := by
  have h0 := ae_eq_zero_of_deriv_eq_zero hΨ hg.aestronglyMeasurable hfin
  have hGi := integrable_substitutionTransport hΨ hinj h0 hg
  have hGl := lintegral_eNorm_substitutionTransport_sq (g := g) hΨ hinj h0
  have hG₂ : MemLp (substitutionTransport Ψ Ψ' g) 2 :=
    hGi.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2
      (hGl ▸ lt_top_iff_ne_top.2 hfin)
  simp_rw [← fourier_substitutionTransport (g := g) hΨ hinj h0]
  rw [← eLpNorm_two_sq_eq_lintegral hGi.continuous_fourier.aestronglyMeasurable,
    hGi.eLpNorm_fourier_two_eq hG₂, eLpNorm_two_sq_eq_lintegral hGi.aestronglyMeasurable, hGl]

end TauCeti
