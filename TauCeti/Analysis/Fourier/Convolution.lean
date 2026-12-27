/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# The inverse Fourier transform of a convolution

Mathlib's convolution theorem `Real.fourier_mul_convolution_eq` says that the Fourier transform of
the convolution of two integrable functions is the product of their Fourier transforms. Since the
inverse Fourier transform is the Fourier transform evaluated at `-x`
(`Real.fourierInv_eq_fourier_neg`), the same holds for the inverse Fourier transform:

`𝓕⁻ (f₁ ⋆ f₂) = 𝓕⁻ f₁ * 𝓕⁻ f₂`

(`Real.fourierInv_mul_convolution_eq`). Read backwards, this writes the pointwise product of two
functions with integrable Fourier transforms as the inverse Fourier transform of an integrable
function, which is how products are handled in Fourier-side Sobolev estimates.

For an integrable real kernel `k` and an integrable function `f` with values in a complex Banach
space, the plain convolution `k ⋆ f` has Fourier transform `𝓕 k • 𝓕 f`, with `k` viewed as complex
valued (`Real.fourier_convolution_eq`).

Finally, the inverse Fourier image of `L¹` is stable under convolution with integrable functions:
for a bounded complex bilinear map `B` and integrable `u` and `v`,

`u ⋆[B] 𝓕⁻ v = 𝓕⁻ (ξ ↦ B (𝓕 u ξ) (v ξ))`

(`Real.convolution_fourierInv_eq`), and the datum on the right is again integrable. This is the
form in which Fourier multipliers act on inverse Fourier transforms of integrable functions, for
instance when a frequency cutoff is removed by subtracting a convolution.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution FourierTransform RealInnerProductSpace

namespace Real

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R]
  [SMulCommClass ℂ R R] [CompleteSpace R]

/-- **The convolution theorem for the inverse Fourier transform.** The inverse Fourier transform
of the convolution of two integrable functions is the product of their inverse Fourier
transforms. -/
theorem fourierInv_mul_convolution_eq {f₁ f₂ : E → R} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (x : E) : 𝓕⁻ (f₁ ⋆[mul ℂ R] f₂) x = 𝓕⁻ f₁ x * 𝓕⁻ f₂ x := by
  simp only [fourierInv_eq_fourier_neg, fourier_mul_convolution_eq hf₁ hf₂]

/-- **The convolution theorem for a real kernel.** For an integrable real kernel `k` and an
integrable `f`, the Fourier transform of `k ⋆ f` is `𝓕 k • 𝓕 f`, with `k` viewed as complex
valued. -/
theorem fourier_convolution_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {k : E → ℝ} {f : E → F} (hk : Integrable k) (hf : Integrable f) (ξ : E) :
    𝓕 (k ⋆ f) ξ = 𝓕 (fun x ↦ (k x : ℂ)) ξ • 𝓕 f ξ := by
  -- The real convolution is the complex one with the kernel viewed as complex valued.
  have hk' : k ⋆ f = (fun x ↦ (k x : ℂ)) ⋆[lsmul ℂ ℂ] f := by
    ext x
    simp only [convolution_lsmul, Complex.coe_smul]
  have hki : Integrable (fun x ↦ (k x : ℂ)) := hk.ofReal
  rw [hk', fourier_smul_convolution_eq hki hf]

section Bilinear

variable {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] {u : V → E} {v : V → F}

/-- **Convolution with an inverse Fourier transform.** For a bounded bilinear map `B` and
integrable `u` and `v`, the convolution of `u` with `𝓕⁻ v` is the inverse Fourier transform of
`ξ ↦ B (𝓕 u ξ) (v ξ)`. This datum is again integrable, since `𝓕 u` is bounded by `∫ ‖u‖`
(`ContinuousLinearMap.integrable_of_bilin_of_bdd_left`). -/
theorem convolution_fourierInv_eq (B : E →L[ℂ] F →L[ℂ] G) (hu : Integrable u)
    (hv : Integrable v) (x : V) :
    (u ⋆[B] 𝓕⁻ v) x = 𝓕⁻ (fun ξ ↦ B (𝓕 u ξ) (v ξ)) x := by
  -- Translating `u` by `x` multiplies its Fourier transform by the character `𝐞 ⟪·, x⟫`.
  have htr : ∀ ξ, 𝐞 ⟪ξ, x⟫ • 𝓕 u ξ = 𝓕 (fun y ↦ u (y - -x)) ξ := fun ξ ↦ by
    rw [TauCeti.fourier_comp_sub_const, inner_neg_left, neg_neg, real_inner_comm]
  calc (u ⋆[B] 𝓕⁻ v) x = ∫ y, B (u y) (𝓕 v (y - x)) := by
        simp only [convolution_def, fourierInv_eq_fourier_neg, neg_sub]
    _ = ∫ y, B (u (y - -x)) (𝓕 v y) := by
        rw [← integral_sub_right_eq_self _ (-x)]
        simp only [sub_neg_eq_add, add_sub_cancel_right]
    _ = ∫ ξ, B (𝓕 (fun y ↦ u (y - -x)) ξ) (v ξ) :=
        ((hu.comp_sub_right (-x)).integral_bilin_fourier_eq hv B).symm
    _ = 𝓕⁻ (fun ξ ↦ B (𝓕 u ξ) (v ξ)) x := by
        simp only [fourierInv_eq, ← htr, Circle.smul_def, map_smul, smul_apply]

end Bilinear

end Real

/-- Convolution of an inverse Fourier transform along `v` has the line symbol evaluated
at the frequency component `⟪ξ, v⟫`. No normalization of `v` is necessary. -/
theorem MeasureTheory.Integrable.integral_smul_fourierInv_sub_smul
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {g : E → X} {K : ℝ → ℂ} (hK : Integrable K) (hg : Integrable g) (v x : E) :
    (∫ t : ℝ, K t • 𝓕⁻ g (x - t • v)) = 𝓕⁻ (fun ξ ↦ 𝓕 K ⟪ξ, v⟫ • g ξ) x := by
  let L := (innerₗ E).flip ∘ₗ LinearMap.toSpanSingleton ℝ E v
  let u := fun ξ ↦ 𝐞 ⟪ξ, x⟫ • g ξ
  have hu : Integrable u := hg.fourierChar_smul (by fun_prop)
  have hL : Continuous fun z : ℝ × E ↦ L z.1 z.2 :=
    continuous_snd.inner (𝕜 := ℝ) (continuous_fst.smul (continuous_const (y := v)))
  have hline (t : ℝ) : VectorFourier.fourierIntegral 𝐞 volume L.flip u t =
      𝓕⁻ g (x - t • v) := by
    unfold L
    rw [VectorFourier.fourierIntegral_flip_comp, LinearMap.flip_flip,
      LinearMap.toSpanSingleton_apply, Real.fourierInv_eq_fourier_neg, neg_sub]
    exact TauCeti.fourier_fourierChar_smul g x (t • v)
  have hsymbol (ξ : E) : VectorFourier.fourierIntegral 𝐞 volume L K ξ = 𝓕 K ⟪ξ, v⟫ := by
    simp only [VectorFourier.fourierIntegral, L, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.toSpanSingleton_apply, innerₗ_apply_apply, real_inner_smul_right,
      Real.fourier_real_eq]
  simp_rw [← hline]
  rw [← VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL hK hu,
    Real.fourierInv_eq]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    simp only [hsymbol, u, Circle.smul_def]
    exact smul_comm _ _ _)
