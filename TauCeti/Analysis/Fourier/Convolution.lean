/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# The inverse Fourier transform of a convolution

Mathlib's convolution theorem `Real.fourier_mul_convolution_eq` says that the Fourier transform of
the convolution of two integrable functions is the product of their Fourier transforms. Since the
inverse Fourier transform is the Fourier transform evaluated at `-x`
(`Real.fourierInv_eq_fourier_neg`), the same holds for the inverse Fourier transform:

`𝓕⁻ (f₁ ⋆ f₂) = 𝓕⁻ f₁ * 𝓕⁻ f₂`

(`Real.fourierInv_mul_convolution_eq`), and likewise `𝓕⁻ (f₁ ⋆ f₂) = 𝓕⁻ f₁ • 𝓕⁻ f₂` for a scalar
`f₁` and a Banach-space valued `f₂` (`Real.fourierInv_smul_convolution_eq`). Read backwards, this
writes the pointwise product of two functions with integrable Fourier transforms as the inverse
Fourier transform of an integrable function, which is how products are handled in Fourier-side
Sobolev estimates.

For a real kernel `k` and a function `f` with values in a complex Banach space, the plain
convolution `k ⋆ f` is the convolution with `k` viewed as complex valued
(`MeasureTheory.convolution_lsmul_ofReal`), so it has Fourier transform `𝓕 k • 𝓕 f`
(`Real.fourier_convolution_eq`).

Finally, the inverse Fourier image of `L¹` is stable under convolution with integrable functions:
for a bounded complex bilinear map `B` and integrable `u` and `v`,

`u ⋆[B] 𝓕⁻ v = 𝓕⁻ (ξ ↦ B (𝓕 u ξ) (v ξ))`

(`Real.convolution_fourierInv_eq`), and the datum on the right is again integrable. This is the
form in which Fourier multipliers act on inverse Fourier transforms of integrable functions, for
instance when a frequency cutoff is removed by subtracting a convolution.

For a continuous integrable `χ` with integrable Fourier transform, for instance a smooth compactly
supported one, multiplication by `χ` on one side of the inverse Fourier transform is convolution
with a Fourier transform of `χ` on the other: `𝓕⁻ (𝓕 χ ⋆ h) = χ • 𝓕⁻ h`
(`Real.fourierInv_fourier_convolution_eq`) and `𝓕⁻ (χ • h) = 𝓕⁻ χ ⋆ 𝓕⁻ h`
(`Real.fourierInv_smul_eq_convolution`) for integrable `h`. With Young's inequality the latter
gives `‖𝓕⁻ (χ • h)‖_p ≤ ‖𝓕⁻ χ‖_p ‖𝓕⁻ h‖₁` for `1 ≤ p` (`Real.eLpNorm_fourierInv_smul_le`).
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

/-- **The convolution theorem for the inverse Fourier transform, scalar version.** For an
integrable scalar `f₁` and an integrable `f₂` with values in a complex Banach space, the inverse
Fourier transform of `f₁ ⋆ f₂` is `𝓕⁻ f₁ • 𝓕⁻ f₂`. -/
theorem fourierInv_smul_convolution_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f₁ : E → ℂ} {f₂ : E → F} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (x : E) : 𝓕⁻ (f₁ ⋆[lsmul ℂ ℂ] f₂) x = 𝓕⁻ f₁ x • 𝓕⁻ f₂ x := by
  simp only [fourierInv_eq_fourier_neg, fourier_smul_convolution_eq hf₁ hf₂]

/-- **The convolution theorem for a real kernel.** For an integrable real kernel `k` and an
integrable `f`, the Fourier transform of `k ⋆ f` is `𝓕 k • 𝓕 f`, with `k` viewed as complex
valued. -/
theorem fourier_convolution_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {k : E → ℝ} {f : E → F} (hk : Integrable k) (hf : Integrable f) (ξ : E) :
    𝓕 (k ⋆ f) ξ = 𝓕 (fun x ↦ (k x : ℂ)) ξ • 𝓕 f ξ := by
  rw [convolution_lsmul_ofReal]
  exact fourier_smul_convolution_eq hk.ofReal hf ξ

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

section FourierInversion

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {χ : V → ℂ} {h : V → X}

/-- For a continuous integrable `χ` with integrable Fourier transform and an integrable `h`,
convolution with `𝓕 χ` on the Fourier side is multiplication by `χ` after the inverse Fourier
transform. -/
theorem fourierInv_fourier_convolution_eq (hχc : Continuous χ) (hχi : Integrable χ)
    (hχF : Integrable (𝓕 χ)) (hh : Integrable h) : 𝓕⁻ (𝓕 χ ⋆[lsmul ℂ ℂ] h) = χ • 𝓕⁻ h := by
  ext x
  rw [Pi.smul_apply', fourierInv_smul_convolution_eq hχF hh, hχc.fourierInv_fourier_eq hχi hχF]

/-- For a continuous integrable `χ` with integrable Fourier transform and an integrable `h`, the
inverse Fourier transform of `χ • h` is the convolution of `𝓕⁻ χ` with `𝓕⁻ h`. -/
theorem fourierInv_smul_eq_convolution (hχc : Continuous χ) (hχi : Integrable χ)
    (hχF : Integrable (𝓕 χ)) (hh : Integrable h) : 𝓕⁻ (χ • h) = 𝓕⁻ χ ⋆[lsmul ℂ ℂ] 𝓕⁻ h := by
  -- `𝓕⁻ χ` is `𝓕 χ` reflected, hence integrable.
  have hK : Integrable (𝓕⁻ χ) := by
    rw [funext (fourierInv_eq_fourier_neg χ)]
    exact hχF.comp_neg
  ext x
  rw [convolution_fourierInv_eq _ hK hh x, hχc.fourier_fourierInv_eq hχi hχF]
  simp only [lsmul_apply, Pi.smul_def']

/-- **Young's inequality for an inverse Fourier transform of a product.** For `1 ≤ p`, a continuous
integrable `χ` with integrable Fourier transform and an integrable `h`,
`‖𝓕⁻ (χ • h)‖_p ≤ ‖𝓕⁻ χ‖_p ‖𝓕⁻ h‖₁`. -/
theorem eLpNorm_fourierInv_smul_le {p : ENNReal} (hp : 1 ≤ p) (hχc : Continuous χ)
    (hχi : Integrable χ) (hχF : Integrable (𝓕 χ)) (hh : Integrable h) :
    eLpNorm (𝓕⁻ (χ • h)) p volume ≤ eLpNorm (𝓕⁻ χ) p volume * eLpNorm (𝓕⁻ h) 1 volume := by
  have hL : ‖(lsmul ℂ ℂ : ℂ →L[ℂ] X →L[ℂ] X)‖ₑ ≤ 1 := by
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.2 opNNNorm_lsmul_le
  rw [fourierInv_smul_eq_convolution hχc hχi hχF hh, ← one_mul (_ * _), ← mul_assoc]
  exact (eLpNorm_convolution_le_of_inv_add_inv_eq _ hp le_rfl (by rw [inv_one, add_comm])
    hχi.continuous_fourierInv.aestronglyMeasurable
    hh.continuous_fourierInv.aestronglyMeasurable).trans (by gcongr)

end FourierInversion

end Real
