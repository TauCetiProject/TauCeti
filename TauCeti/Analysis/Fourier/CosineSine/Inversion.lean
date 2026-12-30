/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
public import TauCeti.Analysis.Fourier.CosineSine
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.JordanTest
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Inversion of the Fourier cosine and sine transforms

Let `f` be integrable on `(0, ∞)`, and let `x > 0` be a point near which `f` has bounded variation,
with one-sided limits `f(x⁻)` and `f(x⁺)`. In the normalization of `TauCeti.fourierCos` and
`TauCeti.fourierSin` each of the two transforms is its own inverse at `x`, in the sense that
`2 ∫₀^R cos(2πxξ) (fourierCos f)(ξ) dξ → (f(x⁻) + f(x⁺)) / 2` as `R → ∞`, and in the same way with
`sin` and `fourierSin`. Both follow from Fourier inversion at a point of bounded variation, applied
to the even and to the odd extension of `f`.

## Main results

* `TauCeti.tendsto_fourierCos_inversion`: inversion of the cosine transform.
* `TauCeti.tendsto_fourierSin_inversion`: inversion of the sine transform.

## References

* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, (2.13.2) and (2.13.4),
  p. 98. Their transforms are rescaled as explained in `TauCeti.Analysis.Fourier.CosineSine`.
* The statements are those of `tendsto_fourierCos_inversion` and `tendsto_fourierSin_inversion` in
  B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
  `SFIT/Fourier/CosineSine.lean`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Real

namespace TauCeti

variable {f : ℝ → ℂ} {x : ℝ}

/-- Inversion at `x > 0` for an integrable function `F` on the line that agrees with `f` on
`(0, ∞)`, with the integral over `[-R, R]` folded onto `[0, R]`. -/
private theorem tendsto_integral_folded {F : ℝ → ℂ} (hF : Integrable F) (hFf : EqOn F f (Ioi 0))
    (hx : 0 < x) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (x - δ) (x + δ))) {fm fp : ℂ}
    (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun R : ℝ ↦ ∫ ξ in (0 : ℝ)..R, (𝐞 (-ξ * x) • 𝓕 F (-ξ) + 𝐞 (ξ * x) • 𝓕 F ξ)) atTop
      (𝓝 ((fm + fp) / 2)) := by
  obtain ⟨δ, hδ, hbv⟩ := hbv
  have hFx : f =ᶠ[𝓝 x] F := (hFf.eventuallyEq_of_mem (Ioi_mem_nhds hx)).symm
  -- shrink the interval so that it lies in `(0, ∞)`, where `F = f`
  have hε : 0 < min δ (x / 2) := lt_min hδ (half_pos hx)
  have hεδ : min δ (x / 2) ≤ δ := min_le_left _ _
  have hεx : min δ (x / 2) ≤ x / 2 := min_le_right _ _
  have h := hF.tendsto_intervalIntegral_fourierInv_fourier_of_boundedVariationOn (x := x) hε
    (BoundedVariationOn.congr (hbv.mono (Icc_subset_Icc (by linarith) (by linarith)))
      fun y hy ↦ (hFf (mem_Ioi.2 (by linarith [hy.1]))).symm)
  rw [leftLim_eq_of_tendsto (hm.congr' (hFx.filter_mono nhdsWithin_le_nhds)),
    rightLim_eq_of_tendsto (hp.congr' (hFx.filter_mono nhdsWithin_le_nhds)),
    real_smul, ofReal_inv, ofReal_ofNat, inv_mul_eq_div] at h
  have hi (a b : ℝ) : IntervalIntegrable (fun ξ : ℝ ↦ 𝐞 (ξ * x) • 𝓕 F ξ) volume a b :=
    ((Real.continuous_fourierChar.comp (continuous_mul_const x)).smul
      hF.continuous_fourier).intervalIntegrable _ _
  refine h.congr fun R ↦ ?_
  simpa using intervalIntegral.integral_sub_integral_eq_integral_comp_neg_add
    (hi (-R) R) (hi (-0) 0)

/-- **Inversion of the cosine transform.** Let `f` be integrable on `(0, ∞)`, `x > 0`, and let `f`
have bounded variation on `[x - δ, x + δ]` for some `δ > 0`, with one-sided limits `fm` and `fp` at
`x` from the left and from the right. Then `2 ∫₀^R cos(2πxξ) (fourierCos f)(ξ) dξ` tends to
`(fm + fp) / 2` as `R → ∞`. -/
theorem tendsto_fourierCos_inversion (hf : IntegrableOn f (Ioi 0)) (hx : 0 < x)
    (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (x - δ) (x + δ))) {fm fp : ℂ}
    (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun R : ℝ ↦ 2 * ∫ ξ in (0 : ℝ)..R, (Real.cos (2 * π * x * ξ) : ℂ) * fourierCos f ξ)
      atTop (𝓝 ((fm + fp) / 2)) := by
  refine (tendsto_integral_folded (MeasureTheory.integrable_comp_abs hf)
    (fun y hy ↦ by rw [abs_of_pos hy]) hx hbv hm hp).congr fun R ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  simp only [← fourierCos_eq_fourier hf, fourierCos_apply_neg, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul]
  have h := two_cos (2 * π * x * ξ)
  push_cast
  rw [← mul_assoc (2 : ℂ), h]
  ring_nf

/-- **Inversion of the sine transform.** Let `f` be integrable on `(0, ∞)`, `x > 0`, and let `f`
have bounded variation on `[x - δ, x + δ]` for some `δ > 0`, with one-sided limits `fm` and `fp` at
`x` from the left and from the right. Then `2 ∫₀^R sin(2πxξ) (fourierSin f)(ξ) dξ` tends to
`(fm + fp) / 2` as `R → ∞`. -/
theorem tendsto_fourierSin_inversion (hf : IntegrableOn f (Ioi 0)) (hx : 0 < x)
    (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (x - δ) (x + δ))) {fm fp : ℂ}
    (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) :
    Tendsto (fun R : ℝ ↦ 2 * ∫ ξ in (0 : ℝ)..R, (Real.sin (2 * π * x * ξ) : ℂ) * fourierSin f ξ)
      atTop (𝓝 ((fm + fp) / 2)) := by
  have hF : Integrable fun y : ℝ ↦ (Real.sign y : ℂ) * f |y| := by
    simpa only [real_smul] using hf.integrable_sign_smul_comp_abs
  refine (tendsto_integral_folded hF
    (fun y hy ↦ by simp [abs_of_pos hy, Real.sign_of_pos hy]) hx hbv hm hp).congr fun R ↦ ?_
  have hFs (ξ : ℝ) : 𝓕 (fun y : ℝ ↦ (Real.sign y : ℂ) * f |y|) ξ = -I * fourierSin f ξ := by
    rw [fourierSin_eq_fourier hf, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  simp only [hFs, fourierSin_apply_neg, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have h := two_sin (2 * π * x * ξ)
  push_cast
  rw [← mul_assoc (2 : ℂ), h]
  ring_nf

end TauCeti
