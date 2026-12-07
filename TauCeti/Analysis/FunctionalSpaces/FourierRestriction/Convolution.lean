/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.FunctionalSpaces.FourierRestriction.Basic
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Convolution in the time frequency on Fourier restriction spaces

Multiplying a function `u(t, x)` by a function `η(t)` of time alone convolves its space-time
Fourier transform `F` in the time frequency `τ`: the transform of `ηu` is
`(τ, ξ) ↦ ∫ η̂(ρ) F(τ - ρ, ξ) dρ`, Mathlib's convolution `η̂ ⋆ F(·, ξ)` evaluated at `τ`. So time
cut-offs act on the Fourier restriction norm spaces `X^{w,b}_h` of
`TauCeti.FourierRestrictionSpace` through convolution in the first variable.

The bound proved here is that for every kernel `g` and every real `b`,

`‖g ⋆_τ F‖_{X^{w,b}_h} ≤ (∫ 2^{|b|/2} ⟨ρ⟩^{|b|} |g(ρ)| dρ) ‖F‖_{X^{w,b}_h}`,

where `⟨ρ⟩ = (1 + ρ²)^{1/2}`. Convolution is an average of translations in `τ`, each translation
by `ρ` has norm at most `2^{|b|/2} ⟨ρ⟩^{|b|}` by Peetre's inequality
(`TauCeti.eLpNorm_fourierRestrictionMeasure_comp_sub_le`), and Minkowski's integral inequality
(`TauCeti.lintegral_Lp_lintegral_le`) bounds the norm of the average by the average of the norms.
For a Schwartz cut-off `η` the kernel `η̂` is again a Schwartz function, so the constant is finite
(`SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm`) and multiplication by `η(t)` is bounded on
every `X^{w,b}_h`, whatever `b`, `w` and `h` are. These fixed cut-offs localise the free solutions
and Duhamel integrals of dispersive equations to bounded time intervals.

## Main definitions

* `TauCeti.FourierRestrictionSpace.convolutionFst`: for a kernel `g` with
  `∫ ⟨ρ⟩^{|b|} |g(ρ)| dρ < ∞`, the bounded operator `F ↦ g ⋆_τ F` on `X^{w,b}_h`.

## Main statements

* `TauCeti.eLpNorm_fourierRestrictionMeasure_lintegral_mul_comp_sub_le`: the bound for the
  convolution of `‖F‖` with a nonnegative kernel, as a lower integral.
* `TauCeti.eLpNorm_fourierRestrictionMeasure_convolution_le`: the bound for the convolution
  `g ⋆_τ F` of a vector-valued `F` with a scalar kernel `g`.
* `TauCeti.FourierRestrictionSpace.norm_convolutionFst_le`: the operator norm of `F ↦ g ⋆_τ F`
  on `X^{w,b}_h` is at most `2^{|b|/2} ∫ ⟨ρ⟩^{|b|} |g(ρ)| dρ`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Lemma 2.11 and its proof.
* M. B. Erdogan, N. Tzirakis, *Dispersive Partial Differential Equations: Wellposedness and
  Applications*, London Mathematical Society Student Texts 86, Cambridge University Press, 2016,
  Lemma 3.11.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The translate `((τ, ξ), ρ) ↦ F(τ - ρ, ξ)` of an a.e.-strongly measurable function is
a.e.-strongly measurable on the product with the variable of translation. -/
private theorem aestronglyMeasurable_comp_sub_fst {E : Type*} [TopologicalSpace E]
    {m : Measure Ξ} [SFinite m] {F : ℝ × Ξ → E} (hF : AEStronglyMeasurable F (volume.prod m)) :
    AEStronglyMeasurable (fun q : (ℝ × Ξ) × ℝ => F (q.1.1 - q.2, q.1.2))
      ((volume.prod m).prod volume) := by
  refine hF.comp_quasiMeasurePreserving
    (QuasiMeasurePreserving.prod_of_left (by fun_prop) (.of_forall fun ρ => ?_))
  simpa [sub_eq_add_neg] using (measurePreserving_add_comp_prod volume m
    (g := fun _ : Ξ => -ρ) measurable_const).quasiMeasurePreserving

/-- **Convolution in the time frequency, nonnegative form.** For a nonnegative kernel `g`, the
norm in `X^{w,b}_h` of `(τ, ξ) ↦ ∫ g(ρ) ‖F(τ - ρ, ξ)‖ dρ` is at most
`(∫ g(ρ) 2^{|b|/2} ⟨ρ⟩^{|b|} dρ) ‖F‖_{X^{w,b}_h}`. -/
theorem eLpNorm_fourierRestrictionMeasure_lintegral_mul_comp_sub_le {E : Type*}
    [NormedAddCommGroup E] {m : Measure Ξ} [SFinite m] {h w : Ξ → ℝ} (hh : Measurable h)
    (hw : Measurable w) (b : ℝ) {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g) {F : ℝ × Ξ → E}
    (hF : AEStronglyMeasurable F (volume.prod m)) :
    eLpNorm (fun p => ∫⁻ ρ, g ρ * ‖F (p.1 - ρ, p.2)‖ₑ) 2 (fourierRestrictionMeasure m h w b) ≤
      (∫⁻ ρ, g ρ * ENNReal.ofReal (2 ^ (|b| / 2) * (1 + ρ ^ 2) ^ (|b| / 2))) *
        eLpNorm F 2 (fourierRestrictionMeasure m h w b) := by
  set μ := fourierRestrictionMeasure m h w b
  have hac := fourierRestrictionMeasure_absolutelyContinuous m h w b
  have hG : AEMeasurable (Function.uncurry fun p (ρ : ℝ) => g ρ * ‖F (p.1 - ρ, p.2)‖ₑ)
      (μ.prod volume) :=
    ((hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (aestronglyMeasurable_comp_sub_fst hF).eNorm).mono_ac (hac.prod .rfl)
  have hGi : AEStronglyMeasurable (fun p => ∫⁻ ρ, g ρ * ‖F (p.1 - ρ, p.2)‖ₑ) μ :=
    hG.lintegral_prod_right'.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hGi]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  calc (∫⁻ p, (∫⁻ ρ, g ρ * ‖F (p.1 - ρ, p.2)‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
      ≤ ∫⁻ ρ, (∫⁻ p, (g ρ * ‖F (p.1 - ρ, p.2)‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        lintegral_Lp_lintegral_le hG one_le_two
    _ = ∫⁻ ρ, g ρ * eLpNorm (fun p => F (p.1 - ρ, p.2)) 2 μ := by
        refine lintegral_congr fun ρ => ?_
        have hFρ : AEStronglyMeasurable (fun p : ℝ × Ξ => F (p.1 - ρ, p.2)) μ := by
          have hS := measurePreserving_add_comp_prod volume m (g := fun _ : Ξ => -ρ)
            measurable_const
          exact (by simpa [Function.comp_def, sub_eq_add_neg] using
            hF.comp_measurePreserving hS : AEStronglyMeasurable _ (volume.prod m)).mono_ac hac
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hFρ]
        simp only [ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        rw [lintegral_const_mul'' _ (hFρ.eNorm.pow_const _),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
    _ ≤ ∫⁻ ρ, g ρ * (ENNReal.ofReal (2 ^ (|b| / 2) * (1 + ρ ^ 2) ^ (|b| / 2)) *
          eLpNorm F 2 μ) := by
        gcongr with ρ
        exact eLpNorm_fourierRestrictionMeasure_comp_sub_le hh hw b ρ hF
    _ = _ := by
        simp_rw [← mul_assoc]
        exact lintegral_mul_const'' _ (hg.mul (by fun_prop))

section Convolution

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] {m : Measure Ξ} [SFinite m] {g : ℝ → 𝕜} {F : ℝ × Ξ → E}

/-- The convolution in the first variable of an a.e.-strongly measurable function with an
a.e.-strongly measurable kernel is a.e.-strongly measurable. -/
private theorem aestronglyMeasurable_convolution_fst (hg : AEStronglyMeasurable g)
    (hF : AEStronglyMeasurable F (volume.prod m)) :
    AEStronglyMeasurable (fun p => (g ⋆[lsmul 𝕜 𝕜] fun τ => F (τ, p.2)) p.1)
      (volume.prod m) := by
  simp only [convolution_lsmul]
  exact ((hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).smul
    (aestronglyMeasurable_comp_sub_fst hF)).integral_prod_right'

variable {h w : Ξ → ℝ} {b : ℝ}

/-- **Convolution in the time frequency.** For every real `b`, the convolution
`(τ, ξ) ↦ (g ⋆ F(·, ξ))(τ) = ∫ g(ρ) F(τ - ρ, ξ) dρ` in the first variable has norm in
`X^{w,b}_h` at most `(∫ |g(ρ)| 2^{|b|/2} ⟨ρ⟩^{|b|} dρ) ‖F‖_{X^{w,b}_h}`. -/
theorem eLpNorm_fourierRestrictionMeasure_convolution_le (hh : Measurable h) (hw : Measurable w)
    (b : ℝ) (hg : AEStronglyMeasurable g) (hF : AEStronglyMeasurable F (volume.prod m)) :
    eLpNorm (fun p => (g ⋆[lsmul 𝕜 𝕜] fun τ => F (τ, p.2)) p.1) 2
        (fourierRestrictionMeasure m h w b) ≤
      (∫⁻ ρ, ‖g ρ‖ₑ * ENNReal.ofReal (2 ^ (|b| / 2) * (1 + ρ ^ 2) ^ (|b| / 2))) *
        eLpNorm F 2 (fourierRestrictionMeasure m h w b) := by
  refine (eLpNorm_mono_eNorm ((aestronglyMeasurable_convolution_fst hg hF).mono_ac
    (fourierRestrictionMeasure_absolutelyContinuous m h w b)) fun p => ?_).trans
      (eLpNorm_fourierRestrictionMeasure_lintegral_mul_comp_sub_le hh hw b hg.eNorm hF)
  rw [eNorm_eq_self, convolution_lsmul]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun ρ => eNorm_smul _ _)

/-- Convolution in the first variable respects equality almost everywhere for the Fourier
restriction measure, even where the weight `w` vanishes. -/
private theorem convolution_fst_ae_eq (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g) {F' : ℝ × Ξ → E} (hF : AEStronglyMeasurable F (volume.prod m))
    (hF' : AEStronglyMeasurable F' (volume.prod m))
    (hFF' : F =ᵐ[fourierRestrictionMeasure m h w b] F') :
    (fun p => (g ⋆[lsmul 𝕜 𝕜] fun τ => F (τ, p.2)) p.1) =ᵐ[fourierRestrictionMeasure m h w b]
      fun p => (g ⋆[lsmul 𝕜 𝕜] fun τ => F' (τ, p.2)) p.1 := by
  set μ := fourierRestrictionMeasure m h w b
  have hac := fourierRestrictionMeasure_absolutelyContinuous m h w b
  have hD := hF.sub hF'
  have hG : AEStronglyMeasurable (fun q : (ℝ × Ξ) × ℝ => g q.2 • (F - F') (q.1.1 - q.2, q.1.2))
      (μ.prod volume) :=
    ((hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).smul
      (aestronglyMeasurable_comp_sub_fst hD)).mono_ac (hac.prod .rfl)
  have h0 := eLpNorm_fourierRestrictionMeasure_lintegral_mul_comp_sub_le hh hw b hg.eNorm hD
  rw [(eLpNorm_eq_zero_iff two_ne_zero).2 hFF'.sub_eq, mul_zero,
    nonpos_iff_eq_zero, eLpNorm_eq_zero_iff two_ne_zero] at h0
  filter_upwards [h0, hG.prodMk_left] with p hp hpm
  simp only [convolution_lsmul]
  refine integral_congr_ae ?_
  rw [Pi.zero_apply, ← lintegral_congr fun ρ => eNorm_smul (g ρ) _,
    lintegral_eq_zero_iff' hpm.eNorm] at hp
  filter_upwards [hp] with ρ hρ
  rw [Pi.zero_apply, eNorm_eq_zero, Pi.sub_apply, smul_sub, sub_eq_zero] at hρ
  exact hρ

/-- The finite constant of the convolution bound, as a real number. -/
private theorem lintegral_eNorm_mul_ofReal_eq
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖) :
    ∫⁻ ρ, ‖g ρ‖ₑ * ENNReal.ofReal (2 ^ (|b| / 2) * (1 + ρ ^ 2) ^ (|b| / 2)) =
      ENNReal.ofReal (2 ^ (|b| / 2) * ∫ ρ, (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖) := by
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _)
    (.of_forall fun ρ => by positivity)]
  refine lintegral_congr fun ρ => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  ring_nf

/-- For a kernel with `∫ ⟨ρ⟩^{|b|} |g(ρ)| dρ < ∞`, the convolution in the first variable maps
`X^{w,b}_h` to itself. -/
private theorem memLp_convolution_fst (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (hF : AEStronglyMeasurable F (volume.prod m))
    (hFμ : MemLp F 2 (fourierRestrictionMeasure m h w b)) :
    MemLp (fun p => (g ⋆[lsmul 𝕜 𝕜] fun τ => F (τ, p.2)) p.1) 2
      (fourierRestrictionMeasure m h w b) := by
  refine (eLpNorm_fourierRestrictionMeasure_convolution_le hh hw b hg hF).trans_lt ?_
  rw [lintegral_eNorm_mul_ofReal_eq hgi]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFμ

omit [NormedSpace ℝ E] in
/-- For a kernel with `∫ ⟨ρ⟩^{|b|} |g(ρ)| dρ < ∞` and `F ∈ X^{w,b}_h`, the integral defining the
convolution converges absolutely at almost every point. -/
private theorem ae_integrable_smul_comp_sub (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (hF : AEStronglyMeasurable F (volume.prod m))
    (hFμ : MemLp F 2 (fourierRestrictionMeasure m h w b)) :
    ∀ᵐ p ∂(fourierRestrictionMeasure m h w b), Integrable fun ρ => g ρ • F (p.1 - ρ, p.2) := by
  set μ := fourierRestrictionMeasure m h w b
  have hac := fourierRestrictionMeasure_absolutelyContinuous m h w b
  have hG : AEStronglyMeasurable (fun q : (ℝ × Ξ) × ℝ => g q.2 • F (q.1.1 - q.2, q.1.2))
      (μ.prod volume) :=
    ((hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).smul
      (aestronglyMeasurable_comp_sub_fst hF)).mono_ac (hac.prod .rfl)
  have hN : AEMeasurable (fun p => ∫⁻ ρ, ‖g ρ‖ₑ * ‖F (p.1 - ρ, p.2)‖ₑ) μ :=
    (((hg.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (aestronglyMeasurable_comp_sub_fst hF).eNorm).mono_ac (hac.prod .rfl)).lintegral_prod_right'
  have hlt := (eLpNorm_fourierRestrictionMeasure_lintegral_mul_comp_sub_le hh hw b hg.eNorm
    hF).trans_lt (ENNReal.mul_lt_top ((lintegral_eNorm_mul_ofReal_eq hgi).trans_lt
      ENNReal.ofReal_lt_top) hFμ)
  have hsq := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hlt
  simp only [eNorm_eq_self] at hsq
  filter_upwards [ae_lt_top' (hN.pow_const _) hsq.ne, hG.prodMk_left] with p hp hpm
  rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at hp
  refine ⟨hpm, ?_⟩
  simpa only [HasFiniteIntegral, eNorm_smul] using hp

end Convolution

namespace FourierRestrictionSpace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] {m : Measure Ξ} [SFinite m] {h w : Ξ → ℝ} {b : ℝ} {g : ℝ → 𝕜}

/-- The convolution in the first variable of an element of `X^{w,b}_h`, as an element of
`X^{w,b}_h`. -/
private def convolutionFstLp (hh : Measurable h) (hw : Measurable w) (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (F : FourierRestrictionSpace E m h w b) : FourierRestrictionSpace E m h w b :=
  (memLp_convolution_fst hh hw hg hgi (Lp.stronglyMeasurable F).aestronglyMeasurable
    (Lp.memLp F)).toLp _

private theorem coeFn_convolutionFstLp (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (F : FourierRestrictionSpace E m h w b) :
    convolutionFstLp hh hw hg hgi F =ᵐ[fourierRestrictionMeasure m h w b]
      fun p => (g ⋆[lsmul 𝕜 𝕜] fun τ => F (τ, p.2)) p.1 :=
  MemLp.coeFn_toLp _

private theorem convolutionFstLp_add (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (F₁ F₂ : FourierRestrictionSpace E m h w b) :
    convolutionFstLp hh hw hg hgi (F₁ + F₂) =
      convolutionFstLp hh hw hg hgi F₁ + convolutionFstLp hh hw hg hgi F₂ := by
  have hm (F : FourierRestrictionSpace E m h w b) :
      AEStronglyMeasurable F (volume.prod m) :=
    (Lp.stronglyMeasurable F).aestronglyMeasurable
  refine Lp.ext ?_
  filter_upwards [coeFn_convolutionFstLp hh hw hg hgi (F₁ + F₂),
    coeFn_convolutionFstLp hh hw hg hgi F₁, coeFn_convolutionFstLp hh hw hg hgi F₂,
    Lp.coeFn_add (convolutionFstLp hh hw hg hgi F₁) (convolutionFstLp hh hw hg hgi F₂),
    convolution_fst_ae_eq hh hw hg (hm (F₁ + F₂)) ((hm F₁).add (hm F₂)) (Lp.coeFn_add F₁ F₂),
    ae_integrable_smul_comp_sub hh hw hg hgi (hm F₁) (Lp.memLp F₁),
    ae_integrable_smul_comp_sub hh hw hg hgi (hm F₂) (Lp.memLp F₂)]
    with p h₁₂ h₁ h₂ hadd hcongr hi₁ hi₂
  rw [hadd, Pi.add_apply, h₁₂, h₁, h₂, hcongr]
  simp only [convolution_lsmul, Pi.add_apply, smul_add]
  exact integral_add hi₁ hi₂

private theorem norm_convolutionFstLp_le (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (F : FourierRestrictionSpace E m h w b) :
    ‖convolutionFstLp hh hw hg hgi F‖ ≤
      (2 ^ (|b| / 2) * ∫ ρ, (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖) * ‖F‖ := by
  have hb := eLpNorm_fourierRestrictionMeasure_convolution_le (m := m) hh hw b hg
    (Lp.stronglyMeasurable F).aestronglyMeasurable
  rw [lintegral_eNorm_mul_ofReal_eq hgi] at hb
  rw [convolutionFstLp, Lp.norm_toLp, Lp.norm_def,
    ← ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun ρ => by positivity)),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top F)) hb

variable [SMulCommClass ℝ 𝕜 E]

private theorem convolutionFstLp_smul (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (c : 𝕜) (F : FourierRestrictionSpace E m h w b) :
    convolutionFstLp hh hw hg hgi (c • F) = c • convolutionFstLp hh hw hg hgi F := by
  have hm (F : FourierRestrictionSpace E m h w b) :
      AEStronglyMeasurable F (volume.prod m) :=
    (Lp.stronglyMeasurable F).aestronglyMeasurable
  refine Lp.ext ?_
  filter_upwards [coeFn_convolutionFstLp hh hw hg hgi (c • F),
    coeFn_convolutionFstLp hh hw hg hgi F, Lp.coeFn_smul c (convolutionFstLp hh hw hg hgi F),
    convolution_fst_ae_eq hh hw hg (hm (c • F)) ((hm F).const_smul c) (Lp.coeFn_smul c F)]
    with p hc h hs hcongr
  rw [hs, Pi.smul_apply, hc, h, hcongr]
  simp only [convolution_lsmul, Pi.smul_apply, smul_comm (g _) c]
  exact integral_smul c _

/-- **Fixed time cut-offs.** For a kernel `g` with `∫ ⟨ρ⟩^{|b|} |g(ρ)| dρ < ∞`, the convolution
`F ↦ ((τ, ξ) ↦ (g ⋆ F(·, ξ))(τ) = ∫ g(ρ) F(τ - ρ, ξ) dρ)` in the time frequency, as a bounded
linear operator on `X^{w,b}_h`. If `F` is the space-time transform of `u`, then `η̂ ⋆_τ F` is that
of `η(t) u(t, x)`, so the kernel `g = η̂` of a cut-off `η ∈ 𝓢(ℝ)` gives multiplication by `η(t)`.
For a Schwartz function `g` the hypothesis `hgi` is
`SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm`. -/
def convolutionFst (hh : Measurable h) (hw : Measurable w) (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖) :
    FourierRestrictionSpace E m h w b →L[𝕜] FourierRestrictionSpace E m h w b :=
  LinearMap.mkContinuous
    { toFun := convolutionFstLp hh hw hg hgi
      map_add' := convolutionFstLp_add hh hw hg hgi
      map_smul' := convolutionFstLp_smul hh hw hg hgi }
    _ (norm_convolutionFstLp_le hh hw hg hgi)

/-- The operator `TauCeti.FourierRestrictionSpace.convolutionFst` is convolution with `g` in the
first variable. -/
theorem coeFn_convolutionFst (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖)
    (F : FourierRestrictionSpace E m h w b) :
    convolutionFst hh hw hg hgi F =ᵐ[fourierRestrictionMeasure m h w b]
      fun p => (g ⋆[lsmul 𝕜 𝕜] fun τ => F (τ, p.2)) p.1 :=
  coeFn_convolutionFstLp hh hw hg hgi F

/-- **Fixed time cut-offs.** Convolution with `g` in the time frequency has norm at most
`2^{|b|/2} ∫ ⟨ρ⟩^{|b|} |g(ρ)| dρ` on `X^{w,b}_h`. -/
theorem norm_convolutionFst_le (hh : Measurable h) (hw : Measurable w)
    (hg : AEStronglyMeasurable g)
    (hgi : Integrable fun ρ : ℝ => (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖) :
    ‖convolutionFst (𝕜 := 𝕜) (E := E) (m := m) (b := b) hh hw hg hgi‖ ≤
      2 ^ (|b| / 2) * ∫ ρ, (1 + ‖ρ‖ ^ 2) ^ (|b| / 2) * ‖g ρ‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by positivity) (integral_nonneg fun ρ => by positivity)) _

end FourierRestrictionSpace

end TauCeti
