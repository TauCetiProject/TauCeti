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

Let `s ⊆ ℝ` be measurable, let `Ψ : ℝ → ℝ` be injective and differentiable on `s` with derivative
`Ψ'`, and let `g : ℝ → F` be integrable and vanish almost everywhere off `s`, with values in a
complex Hilbert space. The oscillatory integral

`u(t) = ∫ 𝐞(t Ψ(ξ)) g(ξ) dξ`

is a Fourier integral in disguise: the substitution `η = Ψ(ξ)` turns it into the Fourier integral
of `η ↦ g(Ψ⁻¹ η) / |Ψ'(Ψ⁻¹ η)|`, extended by zero off `Ψ '' s`. Plancherel's theorem in `t` then
gives

`∫ ‖u(t)‖² dt = ∫_s ‖g(ξ)‖² / |Ψ'(ξ)| dξ`

whenever the right-hand side is finite (`TauCeti.lintegral_eNorm_integral_fourierChar_mul_smul_sq`).
Finiteness forces `g` to vanish almost everywhere on the critical set `{Ψ' = 0}`, which the
substitution does not see. Working on a set lets one apply the identity on each interval of
monotonicity of a phase that is not globally injective.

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
  {s : Set ℝ} {Ψ Ψ' : ℝ → ℝ} {g : ℝ → F}

/-- The function `η ↦ g(ξ) / |Ψ'(ξ)|` at `η = -Ψ(ξ)` for `ξ ∈ s`, extended by zero off the image
of `s` under `-Ψ`. Its Fourier integral at `t` is `∫ 𝐞(t Ψ(ξ)) g(ξ) dξ`
(`fourier_substitutionTransport`). -/
private noncomputable def substitutionTransport (s : Set ℝ) (Ψ Ψ' : ℝ → ℝ) (g : ℝ → F) : ℝ → F :=
  Function.extend (fun ξ : s ↦ -Ψ ξ) (fun ξ : s ↦ |Ψ' ξ|⁻¹ • g ξ) 0

private theorem injective_neg_comp (hinj : InjOn Ψ s) :
    Function.Injective fun ξ : s ↦ -Ψ ξ :=
  fun a b h ↦ Subtype.ext (hinj a.property b.property (neg_inj.1 h))

private theorem injOn_neg_comp (hinj : InjOn Ψ s) : InjOn (fun ξ ↦ -Ψ ξ) s :=
  fun _ ha _ hb h ↦ hinj ha hb (neg_inj.1 h)

private theorem hasDerivWithinAt_neg_comp (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) :
    ∀ ξ ∈ s, HasDerivWithinAt (fun ξ ↦ -Ψ ξ) (-Ψ' ξ) s ξ :=
  fun ξ hξ ↦ (hΨ ξ hξ).neg

private theorem substitutionTransport_eq_zero {η : ℝ}
    (hη : η ∉ (fun ξ ↦ -Ψ ξ) '' s) : substitutionTransport s Ψ Ψ' g η = 0 := by
  refine (Function.extend_apply' _ _ _ ?_).trans (Pi.zero_apply η)
  rintro ⟨⟨ξ, hξ⟩, h⟩
  exact hη ⟨ξ, hξ, h⟩

private theorem substitutionTransport_neg_apply (hinj : InjOn Ψ s) {ξ : ℝ} (hξ : ξ ∈ s) :
    substitutionTransport s Ψ Ψ' g (-Ψ ξ) = |Ψ' ξ|⁻¹ • g ξ :=
  (injective_neg_comp hinj).extend_apply _ _ ⟨ξ, hξ⟩

omit [InnerProductSpace ℂ F] in
/-- If `∫_s ‖g‖² / |Ψ'|` is finite, then `g` vanishes almost everywhere on the critical set
`{Ψ' = 0}` in `s`. -/
private theorem ae_eq_zero_of_deriv_eq_zero (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ)
    (hg : AEStronglyMeasurable g) (hfin : ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ ≠ ∞) :
    ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0 := by
  have hΨ'm : AEMeasurable Ψ' (volume.restrict s) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).measurable.comp_aemeasurable
      (aemeasurable_fderivWithin volume hs fun ξ hξ ↦ (hΨ ξ hξ).hasFDerivWithinAt)
  have hm : AEMeasurable (fun ξ ↦ ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ) (volume.restrict s) :=
    (hg.restrict.eNorm.pow_const 2).div hΨ'm.eNorm
  filter_upwards [ae_lt_top' hm hfin] with ξ hξ h0
  by_contra hne
  rw [h0, eNorm_zero, ENNReal.div_zero (pow_ne_zero 2 (eNorm_ne_zero.2 hne))] at hξ
  exact lt_irrefl _ hξ

/-- Where `g` vanishes on the critical set of `Ψ`, multiplying the transported function back by
the Jacobian `|Ψ'|` recovers `g` on `s`. -/
private theorem abs_smul_substitutionTransport (hs : MeasurableSet s) (hinj : InjOn Ψ s)
    (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0) :
    ∀ᵐ ξ ∂volume.restrict s, |Ψ' ξ| • substitutionTransport s Ψ Ψ' g (-Ψ ξ) = g ξ := by
  filter_upwards [h0, ae_restrict_mem hs] with ξ hξ hξs
  by_cases ha : Ψ' ξ = 0
  · rw [ha, abs_zero, zero_smul, hξ ha]
  · rw [substitutionTransport_neg_apply hinj hξs, smul_inv_smul₀ (abs_ne_zero.2 ha)]

private theorem integrable_substitutionTransport (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) (hinj : InjOn Ψ s)
    (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0) (hg : Integrable g) :
    Integrable (substitutionTransport s Ψ Ψ' g) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ fun η hη ↦
    substitutionTransport_eq_zero hη
  refine (integrableOn_image_iff_integrableOn_abs_deriv_smul hs
    (hasDerivWithinAt_neg_comp hΨ) (injOn_neg_comp hinj) _).2 ?_
  refine hg.integrableOn.congr ?_
  filter_upwards [abs_smul_substitutionTransport (g := g) hs hinj h0] with ξ hξ
  rw [abs_neg, hξ]

/-- `|a| ‖|a|⁻¹ v‖² = ‖v‖² / |a|`, provided `v = 0` when `a = 0`. -/
private theorem ofReal_abs_mul_eNorm_inv_abs_smul_sq {a : ℝ} {v : F} (h : a = 0 → v = 0) :
    ENNReal.ofReal |a| * ‖|a|⁻¹ • v‖ₑ ^ 2 = ‖v‖ₑ ^ 2 / ‖a‖ₑ := by
  rcases eq_or_ne a 0 with ha | ha
  · simp [ha, h ha]
  have hpos : 0 < |a| := abs_pos.2 ha
  have key : |a| * ‖|a|⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / |a| := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]
    field_simp
  simpa [← ofReal_norm, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, hpos]
    using congrArg ENNReal.ofReal key

/-- The square integral of the transported function is the weighted square integral of `g`
over `s`. -/
private theorem lintegral_eNorm_substitutionTransport_sq (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) (hinj : InjOn Ψ s)
    (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0) :
    ∫⁻ η, ‖substitutionTransport s Ψ Ψ' g η‖ₑ ^ 2 = ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ := by
  rw [← setLIntegral_eq_of_support_subset (s := (fun ξ ↦ -Ψ ξ) '' s) fun η hη ↦
      by_contra fun h ↦ hη <| by simp [substitutionTransport_eq_zero h],
    lintegral_image_eq_lintegral_abs_deriv_mul hs
      (hasDerivWithinAt_neg_comp hΨ) (injOn_neg_comp hinj)]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [(ae_restrict_iff' hs).1 h0] with ξ hξ hξs
  rw [abs_neg, substitutionTransport_neg_apply hinj hξs,
    ofReal_abs_mul_eNorm_inv_abs_smul_sq (hξ hξs)]

/-- The Fourier integral of the transported function at `t` is `∫ 𝐞(t Ψ(ξ)) g(ξ) dξ`. -/
private theorem fourier_substitutionTransport (hs : MeasurableSet s)
    (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ) (hinj : InjOn Ψ s)
    (hgs : ∀ᵐ ξ, ξ ∉ s → g ξ = 0) (h0 : ∀ᵐ ξ ∂volume.restrict s, Ψ' ξ = 0 → g ξ = 0)
    (t : ℝ) :
    𝓕 (substitutionTransport s Ψ Ψ' g) t = ∫ ξ, 𝐞 (t * Ψ ξ) • g ξ := by
  rw [Real.fourier_real_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (fun ξ ↦ -Ψ ξ) '' s) fun η hη ↦ by
        rw [substitutionTransport_eq_zero hη, smul_zero],
    integral_image_eq_integral_abs_deriv_smul hs
      (hasDerivWithinAt_neg_comp hΨ) (injOn_neg_comp hinj),
    ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := s)
      (f := fun ξ ↦ 𝐞 (t * Ψ ξ) • g ξ) (hgs.mono fun ξ hξ hξs ↦ by
      rw [hξ hξs, smul_zero])]
  refine setIntegral_congr_ae₀ hs.nullMeasurableSet ?_
  filter_upwards [(ae_restrict_iff' hs).1 (abs_smul_substitutionTransport (g := g) hs hinj h0)]
    with ξ hξ hξs
  rw [abs_neg, smul_comm, hξ hξs, neg_mul, neg_neg, mul_comm]

/-- **Plancherel's theorem after a substitution of the frequency variable.** Let `s ⊆ ℝ` be
measurable and `Ψ : ℝ → ℝ` injective and differentiable on `s` with derivative `Ψ'`. If `g` is
integrable, vanishes almost everywhere off `s`, and has `∫_s ‖g‖² / |Ψ'| < ∞`, then

`∫ ‖∫ 𝐞(t Ψ(ξ)) g(ξ) dξ‖² dt = ∫_s ‖g(ξ)‖² / |Ψ'(ξ)| dξ`.

For the symbol `exp(i t φ(2πξ))` of a dispersive group on the line, `Ψ(ξ) = φ(2πξ) / (2π)` has
`Ψ'(ξ) = φ'(2πξ)`, and this is the smoothing identity of Kenig, Ponce and Vega. Taking for `s` an
interval of monotonicity of `φ` lets one apply it piecewise to phases that are not globally
injective. -/
theorem lintegral_eNorm_integral_fourierChar_mul_smul_sq [CompleteSpace F]
    (hs : MeasurableSet s) (hΨ : ∀ ξ ∈ s, HasDerivWithinAt Ψ (Ψ' ξ) s ξ)
    (hinj : InjOn Ψ s) (hg : Integrable g) (hgs : ∀ᵐ ξ, ξ ∉ s → g ξ = 0)
    (hfin : ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ ≠ ∞) :
    ∫⁻ t, ‖∫ ξ, 𝐞 (t * Ψ ξ) • g ξ‖ₑ ^ 2 = ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖Ψ' ξ‖ₑ := by
  have h0 := ae_eq_zero_of_deriv_eq_zero hs hΨ hg.aestronglyMeasurable hfin
  have hGi := integrable_substitutionTransport hs hΨ hinj h0 hg
  have hGl := lintegral_eNorm_substitutionTransport_sq (g := g) hs hΨ hinj h0
  have hG₂ : MemLp (substitutionTransport s Ψ Ψ' g) 2 :=
    hGi.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2
      (hGl ▸ lt_top_iff_ne_top.2 hfin)
  simp_rw [← fourier_substitutionTransport (g := g) hs hΨ hinj hgs h0]
  rw [← eLpNorm_two_sq_eq_lintegral hGi.continuous_fourier.aestronglyMeasurable,
    hGi.eLpNorm_fourier_two_eq hG₂, eLpNorm_two_sq_eq_lintegral hGi.aestronglyMeasurable, hGl]

end TauCeti
