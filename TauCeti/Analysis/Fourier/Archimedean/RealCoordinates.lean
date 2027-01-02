/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Analysis.Fourier.Archimedean.SelfDual
import TauCeti.Analysis.Complex.Euclidean.DotProduct
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Fourier transform on `ℂ^n` in real coordinates

Take the standard character `ψ_ℂ` of `ℂ` (`TauCeti.complexTraceChar`) and the product of its
self-dual measures, which are twice Lebesgue measure on `ℂ`. In the real coordinates
`TauCeti.complexToRealPi` the pairings are related by `2 Re (w · z) = (2 conj w) · z`, so the
substitution `v = 2 conj w` turns the Fourier transform on `ℝ^(2n)` for `𝐞` into the one on `ℂ^n`
for `ψ_ℂ`.

## Main results

* `TauCeti.pi_two_smul_volume_complex`: the product measure is `2 ^ n` times Lebesgue measure.
* `TauCeti.integral_eq_two_pow_smul_integral_complexToRealPi_star`: integration over `ℝ^(2n)` in the
  coordinates `v = 2 conj w`.
* `TauCeti.fourierIntegral_complexToRealPi`: the comparison of the two Fourier transforms.
-/

public section

open MeasureTheory Matrix
open scoped FourierTransform ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The product of twice the Lebesgue measures is `2 ^ n` times Lebesgue measure on `ℂ^n`. -/
theorem pi_two_smul_volume_complex :
    (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • (volume : Measure ℂ)) =
      (2 : NNReal) ^ Fintype.card ι • (volume : Measure (ι → ℂ)) := by
  have h : (fun _ : ι ↦ (2 : ℝ≥0∞) • (volume : Measure ℂ)) = fun _ ↦ (2 : NNReal) • volume := by
    ext; simp [ENNReal.smul_def]
  rw [h, Measure.pi_smul, Finset.prod_const, Finset.card_univ, volume_pi]

/-- Integration over `ℝ^(2n)` in the coordinates `v = 2 conj w` of `ℂ^n`, with the product of twice
the Lebesgue measures on `ℂ^n`. -/
theorem integral_eq_two_pow_smul_integral_complexToRealPi_star {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : (ι ⊕ ι → ℝ) → E) :
    ∫ v, g v = (2 : ℝ) ^ Fintype.card ι •
      ∫ w : ι → ℂ, g ((2 : ℝ) • complexToRealPi ι (star w))
        ∂Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume := by
  have hstar : MeasurePreserving (star : (ι → ℂ) → ι → ℂ) :=
    volume_preserving_pi fun _ ↦ Complex.conjLIE.measurePreserving
  have h1 := Measure.integral_comp_smul (volume : Measure (ι ⊕ ι → ℝ)) g 2
  rw [← (volume_preserving_complexToRealPi (ι := ι)).integral_comp
      (complexToRealPi ι).toHomeomorph.measurableEmbedding,
    ← hstar.integral_comp (MeasurableEquiv.ofInvolutive star star_involutive
      continuous_star.measurable).measurableEmbedding] at h1
  rw [pi_two_smul_volume_complex, integral_smul_nnreal_measure, h1]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, NNReal.smul_def, smul_smul,
    NNReal.coe_pow, NNReal.coe_ofNat]
  rw [abs_of_pos (by positivity), pow_add, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_smul]

/-- The Fourier transform on `ℝ^(2n)` for the positive kernel `𝐞 (v · u)`, at the real coordinates
of `z`, is `2 ^ n` times the Fourier transform on `ℂ^n` for the positive kernel `ψ_ℂ (w · z)` of
`w ↦ h (2 conj w)`. -/
theorem fourierIntegral_complexToRealPi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : (ι ⊕ ι → ℝ) → E) (z : ι → ℂ) :
    VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ) h (complexToRealPi ι z) =
      (2 : ℝ) ^ Fintype.card ι • VectorFourier.fourierIntegral complexTraceChar⁻¹
        (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ)
        (fun w ↦ h ((2 : ℝ) • complexToRealPi ι (star w))) z := by
  rw [VectorFourier.fourierIntegral_inv_dotProductBilin,
    integral_eq_two_pow_smul_integral_complexToRealPi_star,
    VectorFourier.fourierIntegral_inv_dotProductBilin]
  congr 2 with w
  rw [dotProduct_comm, smul_dotProduct, complexToRealPi_dotProduct, star_star, dotProduct_comm w,
    complexTraceChar_apply, smul_eq_mul]

end TauCeti
