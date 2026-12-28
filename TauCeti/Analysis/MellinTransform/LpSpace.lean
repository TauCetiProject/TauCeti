/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MellinTransform.Fourier
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# The Mellin–Plancherel theorem

The Mellin transform on the imaginary axis, `f ↦ (s ↦ (2π)^{-1/2} 𝓜f(is))`, extends from
`L¹(dt / t) ∩ L²(dt / t)` to a unitary map from `L²((0, ∞), dt / t)` onto `L²(ℝ)`
(`TauCeti.mellinTransformₗᵢ`, `MeasureTheory.Integrable.coeFn_mellinTransformₗᵢ_toLp`). This
includes every function continuous on `(0, ∞)` with compact support there
(`ContinuousOn.memLp_multHaar_of_hasCompactSupport`). The unitary map diagonalizes the dilations:
it carries `f ↦ f (a ·)`, `a > 0`, to multiplication by `a^{-is}`
(`TauCeti.coeFn_mellinTransformₗᵢ_of_ae_eq_comp_mul_left`). These dilations are the operators
`R_0(a, 0)` of the `ax + b` group, so in these coordinates `R_0` acts at the frequency `s` by the
character `a ↦ a^{-is}`.

The construction substitutes `t = e^{-u}`, which carries `dt / t` to Lebesgue measure
(`TauCeti.measurePreserving_exp_neg`) and the Mellin transform on the imaginary axis to the
Fourier transform (`TauCeti.mellin_eq_fourier_exp_neg`), applies Mathlib's Fourier–Plancherel
isometry `MeasureTheory.Lp.fourierTransformₗᵢ`, and rescales the frequency by `2π`. A dilation of
`t` becomes a translation of `u`, which the Fourier transform turns into a modulation
(`MeasureTheory.Lp.coeFn_fourier_translateLp`).

## Main declarations

* `TauCeti.mellinTransformₗᵢ`: the Mellin transform on `L²(dt / t)`, a linear isometric
  equivalence onto `L²(ℝ)`.
* `TauCeti.mellinTransformₗᵢ_apply`, `TauCeti.mellinTransformₗᵢ_symm_apply`: the map and its
  inverse as composites of a substitution, a Fourier transform and a dilation.
* `MeasureTheory.Integrable.coeFn_mellinTransformₗᵢ_toLp`: on `L¹(dt / t) ∩ L²(dt / t)` it is
  `s ↦ (2π)^{-1/2} 𝓜f(is)`.
* `TauCeti.coeFn_mellinTransformₗᵢ_of_ae_eq_comp_mul_left`: it turns the dilation `f ↦ f (a ·)`
  into multiplication by `a^{-is}`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §3.4.1.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped FourierTransform Real

namespace TauCeti

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The Mellin transform on `L²(dt / t)`**, a linear isometric equivalence from
`L²((0, ∞), dt / t)` onto `L²(ℝ)`. On `L¹(dt / t) ∩ L²(dt / t)` it is
`s ↦ (2π)^{-1/2} 𝓜f(is)` (`MeasureTheory.Integrable.coeFn_mellinTransformₗᵢ_toLp`). It is the
composite of the substitution `t = e^{-u}`, the Fourier transform on `L²(ℝ)` and the normalized
dilation by `2π` (`TauCeti.mellinTransformₗᵢ_apply`); `TauCeti.mellinTransformₗᵢ_symm_apply` is
the corresponding formula for the inverse. -/
def mellinTransformₗᵢ : Lp F 2 multHaar ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_exp_neg measurePreserving_neg_log
      (show (fun u ↦ Real.exp (-u)) ∘ (fun t ↦ -Real.log t) =ᵐ[multHaar] id from
        ae_pos_multHaar.mono fun t ht ↦ by simp [Real.exp_log ht])).trans
    ((Lp.fourierTransformₗᵢ ℝ F).trans (Measure.dilateLp volume ℂ 2 (2 * π) Real.two_pi_pos))

variable {F}

/-- The Mellin transform on `L²(dt / t)` is the substitution `t = e^{-u}`, followed by the
Fourier transform on `L²(ℝ)` and the normalized dilation `g ↦ (2π)^{-1/2} g (· / (2π))`. -/
theorem mellinTransformₗᵢ_apply (f : Lp F 2 multHaar) :
    mellinTransformₗᵢ F f = Measure.dilateLp volume ℂ 2 (2 * π) Real.two_pi_pos
      (𝓕 (Lp.compMeasurePreserving (fun u ↦ Real.exp (-u)) measurePreserving_exp_neg f)) := by
  rw [mellinTransformₗᵢ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    Lp.compMeasurePreservingₗᵢEquiv_apply, Lp.fourierTransformₗᵢ_apply]

/-- The inverse of the Mellin transform on `L²(dt / t)` is the normalized dilation
`g ↦ (2π)^{1/2} g (2π ·)`, followed by the inverse Fourier transform on `L²(ℝ)` and the
substitution `u = -log t`. -/
theorem mellinTransformₗᵢ_symm_apply (g : Lp F 2 (volume : Measure ℝ)) :
    (mellinTransformₗᵢ F).symm g =
      Lp.compMeasurePreserving (fun t ↦ -Real.log t) measurePreserving_neg_log
        (𝓕⁻ (Measure.dilateLp volume ℂ 2 (2 * π)⁻¹ (inv_pos.2 Real.two_pi_pos) g)) := by
  rw [mellinTransformₗᵢ, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, Measure.dilateLp_symm,
    Lp.fourierTransformₗᵢ_symm_apply, Lp.compMeasurePreservingₗᵢEquiv_symm_apply]

omit [CompleteSpace F] in
/-- The normalized dilation by `2π` on `L²(ℝ)` carries the weight `(2π)^{-1/2}`. -/
private theorem coeFn_dilateLp_two_pi_of_ae_eq {f : Lp F 2 (volume : Measure ℝ)} {g : ℝ → F}
    (hf : f =ᵐ[volume] g) :
    ⇑(Measure.dilateLp volume ℂ 2 (2 * π) Real.two_pi_pos f) =ᵐ[volume]
      fun s ↦ (2 * π) ^ (-(1 / 2 : ℝ)) • g ((2 * π)⁻¹ • s) := by
  filter_upwards [Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℂ) Real.two_pi_pos hf] with s hs
  simpa using hs

/-- **The Mellin–Plancherel theorem.** On `L¹(dt / t) ∩ L²(dt / t)` the Mellin transform on
`L²(dt / t)` is the Mellin transform on the imaginary axis, `s ↦ (2π)^{-1/2} 𝓜f(is)`. In
particular it agrees with this map on the functions continuous on `(0, ∞)` with compact support
there (`ContinuousOn.memLp_multHaar_of_hasCompactSupport` with `p = 1, 2`). -/
theorem _root_.MeasureTheory.Integrable.coeFn_mellinTransformₗᵢ_toLp {f : ℝ → F}
    (hf₁ : Integrable f multHaar) (hf₂ : MemLp f 2 multHaar) :
    ⇑(mellinTransformₗᵢ F (hf₂.toLp f)) =ᵐ[volume]
      fun s : ℝ ↦ (2 * π) ^ (-(1 / 2 : ℝ)) • mellin f (s * I) := by
  have hg₁ : Integrable (f ∘ fun u ↦ Real.exp (-u)) :=
    measurePreserving_exp_neg.integrable_comp_of_integrable hf₁
  have hg₂ := hf₂.comp_measurePreserving measurePreserving_exp_neg
  rw [mellinTransformₗᵢ_apply, Lp.toLp_compMeasurePreserving hf₂]
  filter_upwards [coeFn_dilateLp_two_pi_of_ae_eq (hg₁.coeFn_fourier_toLp hg₂)] with s hs
  have hM := mellin_eq_fourier_exp_neg f 0 s
  simp only [ofReal_zero, zero_add, Real.rpow_zero, one_smul] at hM
  rw [hs, hM, Function.comp_def]

/-- **The Mellin transform diagonalizes the dilations.** If `g` is the dilation
`t ↦ f (a t)` of `f ∈ L²(dt / t)` by `a > 0`, then the Mellin transform of `g` is that of `f`
multiplied by `a^{-is}`. -/
theorem coeFn_mellinTransformₗᵢ_of_ae_eq_comp_mul_left {a : ℝ} (ha : 0 < a)
    {f g : Lp F 2 multHaar} (hg : g =ᵐ[multHaar] fun t ↦ f (a * t)) :
    ⇑(mellinTransformₗᵢ F g) =ᵐ[volume]
      fun s : ℝ ↦ (a : ℂ) ^ (-(s * I)) • mellinTransformₗᵢ F f s := by
  set e := measurePreserving_exp_neg
  set Lf := Lp.compMeasurePreserving (fun u ↦ Real.exp (-u)) e f
  -- In the variable `u = -log t`, the dilation by `a` is the translation by `-log a`.
  have htr : Lp.compMeasurePreserving (fun u ↦ Real.exp (-u)) e g =
      Measure.translateLp volume 2 (-Real.log a) Lf := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving g e, e.quasiMeasurePreserving.ae_eq_comp hg,
      Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (-Real.log a) Lf,
      (measurePreserving_add_right volume (-Real.log a)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f e)] with u h₁ h₂ h₃ h₄
    simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, neg_add, neg_neg, Real.exp_add, Real.exp_log ha, mul_comm]
  rw [mellinTransformₗᵢ_apply, mellinTransformₗᵢ_apply, htr]
  filter_upwards [coeFn_dilateLp_two_pi_of_ae_eq (Lp.coeFn_fourier_translateLp (-Real.log a) Lf),
    coeFn_dilateLp_two_pi_of_ae_eq (f := 𝓕 Lf) .rfl] with s h₁ h₂
  rw [h₁, h₂, smul_comm]
  congr 1
  rw [Real.fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.2 ha.ne'),
    ← ofReal_log ha.le]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  push_cast
  field_simp

end TauCeti
