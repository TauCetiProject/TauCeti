/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Multiplication of a function of bounded variation by a smooth function

Let `Ω` be an open set of a finite-dimensional real inner product space `E`. For a smooth `χ`
with `|χ| ≤ c`, this file bounds the total variation of `χ u` by

`|D(χ u)|(Ω') ≤ c |Du|(Ω) + ∫_{Ω'} ‖Dχ‖ |u|`

whenever `tsupport χ ∩ Ω' ⊆ Ω`, by the product rule `div (χ φ) = χ div φ + Dχ φ` for test vector
fields. With a smooth cutoff supported in `Ω` and `Ω'` the whole space, this turns a function of
bounded variation on `Ω` into one of bounded variation on the whole space.

## Main results

* `TauCeti.totalVariationOn_mul_le`: the variation of `χ u` for a smooth bounded `χ`.
* `TauCeti.totalVariationOn_splice_le`: the variation of a smooth interpolation of two functions.
* `TauCeti.totalVariationOn_top_mul_le`: the variation on the whole space of `χ u` for a smooth
  cutoff `χ` supported in `Ω` with bounded derivative.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Function Set TopologicalSpace TestFunction
open scoped ENNReal ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u : E → ℝ}

/-- **Multiplication by a smooth function.** Let `χ` be smooth with `|χ| ≤ c`, and let `Ω'` be an
open set with `tsupport χ ∩ Ω' ⊆ Ω`. Every `u` locally integrable on `Ω` satisfies

`|D(χ u)|(Ω') ≤ c |Du|(Ω) + ∫_{Ω'} ‖Dχ‖ |u|`.

For `Ω' = Ω` this is the Leibniz bound on `Ω`. For a cutoff with `tsupport χ ⊆ Ω` and `Ω'` the
whole space, it bounds the variation on the whole space of `χ u`, which vanishes off `Ω`. -/
theorem totalVariationOn_mul_le {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {c : ℝ}
    (hχc : ∀ x, |χ x| ≤ c) {Ω' : Opens E} (hΩ' : tsupport χ ∩ Ω' ⊆ Ω)
    (hu : LocallyIntegrableOn u Ω μ) :
    totalVariationOn μ Ω' (χ * u) ≤
      ENNReal.ofReal c * totalVariationOn μ Ω u + ∫⁻ x in Ω', ‖fderiv ℝ χ x‖ₑ * ‖u x‖ₑ ∂μ := by
  refine totalVariationOn_le_iff.mpr fun φ hφ => ?_
  obtain ⟨χφ, a, _, hχφ, ha, hdiv⟩ := φ.exists_divergenceCLM_smul_eq hφ hχ hχc hΩ'
  have hint (ψ : 𝓓(Ω, ℝ)) : Integrable (fun x => ψ x * u x) μ := by
    simpa using ψ.integrable_smul hu
  have hsplit : ∫ x, divergenceCLM φ x * (χ * u) x ∂μ =
      ∫ x, divergenceCLM χφ x * u x ∂μ - ∫ x, a x * u x ∂μ := by
    rw [← integral_sub (hint _) (hint a)]
    congr 1 with x
    rw [hdiv, Pi.mul_apply]
    ring
  have hrem : ENNReal.ofReal |∫ x, a x * u x ∂μ| ≤
      ∫⁻ x in Ω', ‖fderiv ℝ χ x‖ₑ * ‖u x‖ₑ ∂μ := by
    have h := φ.enorm_integral_apply_le_setLIntegral_enorm hφ (μ := μ)
      (fun x => u x • fderiv ℝ χ x)
    rw [← Real.eNorm_eq_ofReal_abs]
    simpa only [smul_apply, smul_eq_mul, eNorm_smul, ha, mul_comm] using h
  rw [hsplit]
  calc ENNReal.ofReal (∫ x, divergenceCLM χφ x * u x ∂μ - ∫ x, a x * u x ∂μ)
      ≤ ENNReal.ofReal (∫ x, divergenceCLM χφ x * u x ∂μ) +
          ENNReal.ofReal |∫ x, a x * u x ∂μ| := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        linarith [neg_abs_le (∫ x, a x * u x ∂μ)]
    _ ≤ _ := add_le_add ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
          (ofReal_abs_integral_le_ofReal_mul_totalVariationOn χφ hχφ)) hrem

/-- The variation of a smooth splice is at most the sum of the variations of the two functions
on their respective open regions, plus the derivative of the cutoff weighted by their difference.
The open regions need only cover the respective contributions inside the test domain. -/
theorem totalVariationOn_splice_le {a b χ : E → ℝ} {W Wi Wo : Opens E}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1)
    (hWi : tsupport χ ∩ W ⊆ Wi) (hWo : tsupport (fun x ↦ 1 - χ x) ∩ W ⊆ Wo)
    (ha : LocallyIntegrableOn a Wo μ) (hb : LocallyIntegrableOn b Wi μ) :
    totalVariationOn μ W (fun x ↦ χ x * b x + (1 - χ x) * a x) ≤
      totalVariationOn μ Wi b + totalVariationOn μ Wo a +
        ∫⁻ x in W, ‖fderiv ℝ χ x‖ₑ * ‖b x - a x‖ₑ ∂μ := by
  refine totalVariationOn_le_iff.2 fun φ hφ ↦ ?_
  obtain ⟨ψi, ηi, _, hψi, hηi, hdivi⟩ := φ.exists_divergenceCLM_smul_eq hφ hχ
    (fun x ↦ by rw [abs_of_nonneg (hχ₀ x)]; exact hχ₁ x) hWi
  obtain ⟨ψo, ηo, _, hψo, hηo, hdivo⟩ := φ.exists_divergenceCLM_smul_eq hφ
    (contDiff_const.sub hχ) (fun x ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (hχ₁ x))]
      exact sub_le_self _ (hχ₀ x)) hWo
  have hηneg (x : E) : ηo x = -ηi x := by
    rw [hηo, fderiv_const_sub, neg_apply, hηi]
  have hintb (ψ : 𝓓(Wi, ℝ)) : Integrable (fun x ↦ ψ x * b x) μ := by
    simpa using ψ.integrable_smul hb
  have hinta (ψ : 𝓓(Wo, ℝ)) : Integrable (fun x ↦ ψ x * a x) μ := by
    simpa using ψ.integrable_smul ha
  have hremi : Integrable (fun x ↦ ηi x * (b x - a x)) μ := by
    convert (hintb ηi).add (hinta ηo) using 1
    ext x
    rw [Pi.add_apply, hηneg, mul_sub, neg_mul, sub_eq_add_neg]
  set B := ∫ x, divergenceCLM ψi x * b x ∂μ
  set A := ∫ x, divergenceCLM ψo x * a x ∂μ
  set R := ∫ x, ηi x * (b x - a x) ∂μ
  have hsplit : (∫ x, divergenceCLM φ x * (χ x * b x + (1 - χ x) * a x) ∂μ) = B + A - R := by
    dsimp only [B, A, R]
    have hi := hintb (divergenceCLM ψi)
    have ho := hinta (divergenceCLM ψo)
    have h := integral_sub (hi.add ho) hremi
    simp only [Pi.add_apply] at h
    rw [integral_add hi ho] at h
    rw [← h]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [hdivi, hdivo, hηneg]
    ring
  have hrem : ENNReal.ofReal |R| ≤ ∫⁻ x in W, ‖fderiv ℝ χ x‖ₑ * ‖b x - a x‖ₑ ∂μ := by
    dsimp only [R]
    rw [← Real.eNorm_eq_ofReal_abs]
    simpa only [smul_apply, smul_eq_mul, eNorm_smul, hηi, mul_comm] using
      φ.enorm_integral_apply_le_setLIntegral_enorm hφ (μ := μ)
        (fun x ↦ (b x - a x) • fderiv ℝ χ x)
  rw [hsplit]
  calc
    ENNReal.ofReal (B + A - R) ≤ ENNReal.ofReal ((B + A) + |R|) :=
      ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le R])
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add
      (ENNReal.ofReal_add_le.trans (add_le_add
        (ofReal_integral_le_totalVariationOn ψi hψi)
        (ofReal_integral_le_totalVariationOn ψo hψo))) hrem)

/-- **Variation of a cut-off function on the whole space.** If `χ` is smooth with `|χ| ≤ c`,
`‖Dχ‖ ≤ C` and `tsupport χ ⊆ Ω`, then every `u` locally integrable on `Ω` satisfies
`|D(χ u)|(E) ≤ c |Du|(Ω) + C ∫_Ω |u|`. -/
theorem totalVariationOn_top_mul_le {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {c : ℝ}
    (hχc : ∀ x, |χ x| ≤ c) (hχΩ : tsupport χ ⊆ Ω) {C : ℝ} (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C)
    (hu : LocallyIntegrableOn u Ω μ) :
    totalVariationOn μ ⊤ (χ * u) ≤
      ENNReal.ofReal c * totalVariationOn μ Ω u + ENNReal.ofReal C * ∫⁻ x in Ω, ‖u x‖ₑ ∂μ := by
  refine (totalVariationOn_mul_le hχ hχc (Ω' := ⊤) (by simpa using hχΩ) hu).trans
    (add_le_add le_rfl ?_)
  rw [Opens.coe_top, Measure.restrict_univ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator Ω.isOpen.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ (Ω : Set E)
  · rw [indicator_of_mem hx, ← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hC x)) le_rfl
  · have h0 : fderiv ℝ χ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem => hx (hχΩ (tsupport_fderiv_subset ℝ hmem))
    rw [indicator_of_notMem hx, h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_mul]

end TauCeti
