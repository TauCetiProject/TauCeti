/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.LpSpace.Conjugation
import TauCeti.Analysis.Fourier.LpSpace.Modulation

/-!
# Convolution theorems for square-integrable functions

For integrable `f` and `g` the Fourier transform turns convolution into multiplication
(`Real.fourier_mul_convolution_eq` in Mathlib). For square-integrable `f` and `g` on a
finite-dimensional real inner product space, the transforms `𝓕 f` and `𝓕 g` exist only as
elements of `L²`, and the convolution `f ∗ g` is bounded and continuous but need not be
integrable. Both identities survive in the dual form, with the unitary Fourier transform on `L²`
on the side where the factors are only square integrable:

* the convolution `(f ∗ g)(x) = ∫ f(t) g(x - t) dt`, which converges absolutely at every `x`, is
  the inverse Fourier integral of the integrable product `𝓕 f · 𝓕 g`:
  `(f ∗ g)(x) = ∫ 𝓕 f(ξ) 𝓕 g(ξ) e^{2πi⟪ξ, x⟫} dξ`;
* the Fourier integral of the integrable product `f g` is the convolution of the transforms:
  `𝓕(f g)(ξ) = ∫ 𝓕 f(η) 𝓕 g(ξ - η) dη`.

Both hold at every point, not only almost everywhere. Each side is an `L²` pairing, and the
bilinear form of Plancherel's theorem (`MeasureTheory.Lp.integral_mul_eq_integral_fourier_neg_mul`)
carries it to the Fourier side, where modulation becomes translation
(`MeasureTheory.Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul`). The first identity follows
from the second applied to `𝓕 f` and `𝓕 g`, because the Fourier transform on `L²` applied twice is
the reflection (`MeasureTheory.Lp.coeFn_fourier_fourier`).

These identities are the Fourier-side description of products and convolutions used for the
Hilbert transform on the line: the semigroup law of the conjugate Poisson kernels, Bedrosian's
theorem on the transform of a product with separated spectra, and Tricomi's identity.

## Main declarations

* `MeasureTheory.MemLp.fourier_mul_eq_integral_fourier_mul_fourier`: for `f, g ∈ L²`,
  `𝓕(f g)(ξ) = ∫ 𝓕 f(η) 𝓕 g(ξ - η) dη` at every `ξ`.
* `MeasureTheory.MemLp.convolution_eq_integral_fourier_mul_fourier`: for `f, g ∈ L²`,
  `∫ f(t) g(x - t) dt = ∫ 𝓕 f(ξ) 𝓕 g(ξ) e^{2πi⟪ξ, x⟫} dξ` at every `x`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Section 2.2.4.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I.
-/

public section

open Real
open scoped FourierTransform RealInnerProductSpace

namespace MeasureTheory.MemLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f g : E → ℂ}

/-- **The Fourier transform of a product of two `L²` functions** is the convolution of their
`L²` Fourier transforms: for `f, g ∈ L²`, the Fourier integral of the integrable function `f g`
is `𝓕(f g)(ξ) = ∫ 𝓕 f(η) 𝓕 g(ξ - η) dη` at every `ξ`, where `𝓕 f` and `𝓕 g` are the Fourier
transforms on `L²`. -/
theorem fourier_mul_eq_integral_fourier_mul_fourier (hf : MemLp f 2) (hg : MemLp g 2) (ξ : E) :
    𝓕 (fun x ↦ f x * g x) ξ =
      ∫ η, (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E)) η *
        (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure E)) (ξ - η) := by
  -- Absorb the character into `g`: the modulation of `g` by frequency `-ξ` is again in `L²`.
  have hm : MemLp (fun x ↦ (𝐞 ⟪x, -ξ⟫ : ℂ) • g x) 2 :=
    (memLp_top_fourierChar_inner (-ξ)).smul (r := 2) hg
  -- Its `L²` Fourier transform is `η ↦ 𝓕 g (η + ξ)`.
  have hT : (𝓕 (hm.toLp _) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun η ↦ (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure E)) (η + ξ) := by
    have hmod := Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul (v := -ξ)
      (f := hg.toLp g) (g := hm.toLp _) (by
        filter_upwards [hm.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
        rw [h₁, h₂, real_inner_comm])
    rw [hmod, neg_neg]
    exact Measure.coeFn_translateLp ξ _
  calc 𝓕 (fun x ↦ f x * g x) ξ
      = ∫ x, hf.toLp f x * hm.toLp _ x := by
        rw [Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp, hm.coeFn_toLp] with x h₁ h₂
        rw [h₁, h₂, inner_neg_right]
        simp only [Circle.smul_def, smul_eq_mul]
        ring
    _ = ∫ η, (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E)) (-η) *
          (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure E)) (η + ξ) := by
        rw [Lp.integral_mul_eq_integral_fourier_neg_mul]
        refine integral_congr_ae ?_
        filter_upwards [hT] with η hη
        rw [hη]
    _ = _ := by
        rw [← integral_neg_eq_self]
        simp only [neg_neg, neg_add_eq_sub]

/-- **The convolution of two `L²` functions on the Fourier side**: for `f, g ∈ L²`, the
convolution `(f ∗ g)(x) = ∫ f(t) g(x - t) dt` is the inverse Fourier integral of the integrable
product of the `L²` Fourier transforms, `(f ∗ g)(x) = ∫ 𝓕 f(ξ) 𝓕 g(ξ) e^{2πi⟪ξ, x⟫} dξ`, at every
`x`. -/
theorem convolution_eq_integral_fourier_mul_fourier (hf : MemLp f 2) (hg : MemLp g 2) (x : E) :
    ∫ t, f t * g (x - t) =
      ∫ ξ, (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E)) ξ *
        (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure E)) ξ * 𝐞 ⟪ξ, x⟫ := by
  set F := (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E))
  set G := (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure E))
  -- The product formula for `F` and `G` at `-x`, where `𝓕 F` and `𝓕 G` are reflections of `f`
  -- and `g`.
  have h := fourier_mul_eq_integral_fourier_mul_fourier (Lp.memLp F) (Lp.memLp G) (-x)
  rw [Lp.toLp_coeFn, Lp.toLp_coeFn] at h
  have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  have hsub := (volume.measurePreserving_sub_left (-x)).quasiMeasurePreserving
  calc ∫ t, f t * g (x - t)
      = ∫ η, f (-η) * g (x + η) := by
        rw [← integral_neg_eq_self]
        simp only [sub_neg_eq_add]
    _ = ∫ η, (𝓕 F : Lp ℂ 2 (volume : Measure E)) η *
          (𝓕 G : Lp ℂ 2 (volume : Measure E)) (-x - η) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_fourier_fourier (hf.toLp f), hneg.ae hf.coeFn_toLp,
          hsub.ae (Lp.coeFn_fourier_fourier (hg.toLp g)), hsub.ae (hneg.ae hg.coeFn_toLp)]
          with η h₁ h₂ h₃ h₄
        rw [h₁, h₂, h₃, h₄, show -(-x - η) = x + η by abel]
    _ = _ := by
        rw [← h, Real.fourier_eq]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        simp only [inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul]
        ring

end MeasureTheory.MemLp
