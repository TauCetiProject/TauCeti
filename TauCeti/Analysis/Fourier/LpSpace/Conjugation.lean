/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Function.L1Space.Star
/-!
# Conjugation and bilinear Parseval in L²

Conjugating a square-integrable complex-valued function conjugates its Fourier transform
and reflects the frequency variable. This gives Parseval's identity for the bilinear integral
of a product, with one of the Fourier transforms evaluated at the negative frequency.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I.
-/

public section

open Complex MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate InnerProductSpace

namespace MeasureTheory.Lp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem fourier_star_schwartz (φ : 𝓢(E, ℂ)) :
    𝓕 (star (φ.toLp 2)) = compMeasurePreserving Neg.neg
      (Measure.measurePreserving_neg (volume : Measure E)) (star (𝓕 (φ.toLp 2))) := by
  let μ : Measure E := volume
  have hneg : MeasurePreserving (Neg.neg : E → E) μ μ := Measure.measurePreserving_neg μ
  have hm : MemLp (star (φ : E → ℂ)) 2 μ := (φ.memLp 2 two_ne_zero μ).star
  have hi : Integrable (star (φ : E → ℂ)) μ := integrable_star_iff.mpr φ.integrable
  have he : star (φ.toLp 2 : Lp ℂ 2 μ) = hm.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (φ.toLp 2 : Lp ℂ 2 μ), φ.coeFn_toLp two_ne_zero μ,
      hm.coeFn_toLp]
      with x h₁ h₂ h₃
    rw [h₁, h₃, Pi.star_apply, Pi.star_apply, h₂]
  refine Lp.ext ?_
  rw [he, SchwartzMap.toLp_fourier_eq]
  filter_upwards [hi.coeFn_fourier_toLp hm,
    Lp.coeFn_compMeasurePreserving (star ((𝓕 φ).toLp 2)) hneg,
    hneg.quasiMeasurePreserving.ae (Lp.coeFn_star ((𝓕 φ).toLp 2 : Lp ℂ 2 μ)),
    hneg.quasiMeasurePreserving.ae ((𝓕 φ).coeFn_toLp two_ne_zero μ)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Function.comp_apply, h₃, Pi.star_apply, h₄]
  exact Real.fourier_star_apply φ x

/-- Pointwise conjugation on complex L² conjugates and reflects the Fourier spectrum. -/
theorem fourier_star (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (star f) = compMeasurePreserving Neg.neg
      (Measure.measurePreserving_neg (volume : Measure E)) (star (𝓕 f)) := by
  have hc : Continuous (fun f : Lp ℂ 2 (volume : Measure E) ↦ 𝓕 (star f)) :=
    FourierTransform.continuous_fourier.comp continuous_star
  have hd : Continuous (fun f : Lp ℂ 2 (volume : Measure E) ↦ compMeasurePreserving Neg.neg
      (Measure.measurePreserving_neg (volume : Measure E)) (star (𝓕 f))) :=
    (isometry_compMeasurePreserving (Measure.measurePreserving_neg _)).continuous.comp
      (continuous_star.comp FourierTransform.continuous_fourier)
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := E) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer hc hd (funext fourier_star_schwartz)) f


/-- Bilinear Parseval for complex L² functions, with reflection in the first frequency argument. -/
theorem integral_mul_eq_integral_fourier_neg_mul (f g : Lp ℂ 2 (volume : Measure E)) :
    (∫ x : E, f x * g x) =
      ∫ ξ : E, (𝓕 f : Lp ℂ 2 (volume : Measure E)) (-ξ) *
        (𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hn := Measure.measurePreserving_neg (volume : Measure E)
  calc
    (∫ x : E, f x * g x) = ⟪star f, g⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_star f] with x hx
      simp only [hx, Pi.star_apply, RCLike.inner_apply, Complex.star_def, conj_conj, mul_comm]
    _ = ⟪𝓕 (star f), 𝓕 g⟫_ℂ := (Lp.inner_fourier_eq (star f) g).symm
    _ = _ := by
      rw [fourier_star, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving (star (𝓕 f : Lp ℂ 2 (volume : Measure E))) hn,
        hn.quasiMeasurePreserving.ae (Lp.coeFn_star (𝓕 f : Lp ℂ 2 (volume : Measure E)))]
        with ξ h₁ h₂
      simp only [h₁, Function.comp_apply, h₂, Pi.star_apply, RCLike.inner_apply,
        Complex.star_def, conj_conj, mul_comm]

end MeasureTheory.Lp
