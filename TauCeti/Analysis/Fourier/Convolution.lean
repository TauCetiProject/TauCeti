/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.Dilation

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

The inverse Fourier image of `L¹` is stable under convolution with integrable functions:
for a bounded complex bilinear map `B` and integrable `u` and `v`,

`u ⋆[B] 𝓕⁻ v = 𝓕⁻ (ξ ↦ B (𝓕 u ξ) (v ξ))`

(`Real.convolution_fourierInv_eq`), and the datum on the right is again integrable. This is the
form in which Fourier multipliers act on inverse Fourier transforms of integrable functions, for
instance when a frequency cutoff is removed by subtracting a convolution.

For convolution along a continuous linear map `A`, the Fourier–Stieltjes symbol uses the
pairing `(y, ξ) ↦ ⟪A y, ξ⟫` (`Integrable.integral_smul_fourierInv_sub_clm_eq`). We use
Mathlib's `VectorFourier.integral_fourierIntegral_smul_eq_flip` for this pairing.
Along a direction `e`, the symbol is the Fourier transform of the line kernel evaluated
at `⟪e, ξ⟫` (`Integrable.fourierInv_smul_fourier_inner`).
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

/-- For an integrable complex kernel `k` and `r > 0`, multiplying frequency data by
`ξ ↦ 𝓕 k (r • ξ)` convolves the inverse transform with the `L¹`-normalized dilation of `k`. -/
theorem _root_.MeasureTheory.Integrable.fourierInv_smul_fourier_comp_smul_eq_convolution
    {k : V → ℂ} (hk : Integrable k) (hv : Integrable v) {r : ℝ} (hr : 0 < r) :
    𝓕⁻ (fun ξ ↦ 𝓕 k (r • ξ) • v ξ) =
      (fun y ↦ (r ^ Module.finrank ℝ V)⁻¹ • k (r⁻¹ • y)) ⋆[lsmul ℂ ℂ] 𝓕⁻ v := by
  funext x
  rw [convolution_fourierInv_eq (lsmul ℂ ℂ) (hk.inv_pow_finrank_smul_comp_inv_smul r) hv x]
  simp only [lsmul_apply, TauCeti.fourier_inv_pow_finrank_smul_comp_inv_smul k hr]

/-- Convolution against a complex density along a continuous linear map `A` acts on inverse
Fourier transforms by the Fourier–Stieltjes symbol for the pairing `(y, ξ) ↦ ⟪A y, ξ⟫`. -/
theorem _root_.MeasureTheory.Integrable.integral_smul_fourierInv_sub_clm_eq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    {μ : Measure W} [SigmaFinite μ] {k : W → ℂ} (hk : Integrable k μ)
    {g : V → G} (hg : Integrable g) (A : W →L[ℝ] V) (x : V) :
    (∫ y, k y • 𝓕⁻ g (x - A y) ∂μ) =
      𝓕⁻ (fun ξ ↦ (∫ y, 𝐞 (-⟪A y, ξ⟫) • k y ∂μ) • g ξ) x := by
  by_cases hG : CompleteSpace G
  swap
  · simp [Real.fourierInv_eq, integral_of_not_completeSpace hG]
  let L := (innerₗ V).comp A.toLinearMap
  have hc : Continuous (fun z : W × V ↦ L z.1 z.2) :=
    (A.continuous.comp continuous_fst).inner continuous_snd
  let a := fun ξ ↦ 𝐞 ⟪ξ, x⟫ • g ξ
  have ha : Integrable a := hg.fourierChar_smul (by fun_prop)
  have he (y : W) : VectorFourier.fourierIntegral 𝐞 volume L.flip a y =
      𝓕⁻ g (x - A y) := by
    unfold L
    rw [VectorFourier.fourierIntegral_flip_comp, flip_innerₗ, Real.fourierInv_eq_fourier_neg,
      neg_sub]
    exact TauCeti.fourier_fourierChar_smul g x (A y)
  simp_rw [← he]
  rw [← VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hc hk ha]
  simp only [Real.fourierInv_eq, VectorFourier.fourierIntegral, a, Circle.smul_def]
  exact integral_congr_ae (.of_forall fun _ ↦ smul_comm _ _ _)

/-- Convolution along the direction `e` with an integrable line kernel acts by the
symbol `ξ ↦ 𝓕 k ⟪e, ξ⟫` on inverse transforms of integrable frequency data. -/
theorem _root_.MeasureTheory.Integrable.fourierInv_smul_fourier_inner
    {k : ℝ → ℂ} (hk : Integrable k) {g : V → G} (hg : Integrable g) (e x : V) :
    𝓕⁻ (fun ξ ↦ 𝓕 k ⟪e, ξ⟫ • g ξ) x = ∫ t : ℝ, k t • 𝓕⁻ g (x - t • e) := by
  simpa only [Real.fourier_real_eq, toSpanSingleton_apply, real_inner_smul_left] using
    (hk.integral_smul_fourierInv_sub_clm_eq hg (toSpanSingleton ℝ e) x).symm

end Bilinear

end Real
