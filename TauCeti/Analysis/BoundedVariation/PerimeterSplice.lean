/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.BoundedVariation.Coarea
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Distribution.TestFunction.NormDuality
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Splicing sets of finite perimeter

The variation of a smooth interpolation is bounded by the variations on the two open
regions of contribution and an error involving the difference of the functions. Coarea
then selects a level of the interpolated indicators that controls the relative perimeter
and gives exact agreement with each input wherever the corresponding cutoff is one.
-/

public section

open MeasureTheory Function Set TopologicalSpace TestFunction
open scoped ContDiff Distributions ENNReal symmDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_divergence_smul_eq {W U : Opens E} (φ : 𝓓(W, E))
    (hφ : ∀ x, ‖φ x‖ ≤ 1) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1) (hU : tsupport χ ∩ W ⊆ U) :
    ∃ (ψ : 𝓓(U, E)) (η : 𝓓(U, ℝ)), (∀ x, ‖ψ x‖ ≤ 1) ∧
      (∀ x, η x = fderiv ℝ χ x (φ x)) ∧
      ∀ x, divergenceCLM ψ x = χ x * divergenceCLM φ x + η x := by
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (A := fun x ↦ χ x • ContinuousLinearMap.id ℝ E) (hχ.smul contDiff_const)
    ((inter_subset_inter_left _ (tsupport_smul_subset_left χ fun _ ↦ ContinuousLinearMap.id ℝ E)
      ).trans hU) φ
  obtain ⟨η, hη⟩ := TestFunction.exists_coe_eq_clm_apply_of_tsupport_inter_subset
    (hχ.fderiv_right le_rfl) ((inter_subset_inter_left _ (tsupport_fderiv_subset ℝ)).trans hU) φ
  have hψ' : (ψ : E → E) = fun x ↦ χ x • φ x := by rw [hψ]; rfl
  refine ⟨ψ, η, ?_, fun x ↦ congrFun hη x, fun x ↦ ?_⟩
  · intro x
    rw [hψ', norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ₀ x)]
    exact (mul_le_of_le_one_right (hχ₀ x) (hφ x)).trans (hχ₁ x)
  · rw [divergenceCLM_apply, divergenceCLM_apply, hψ', hη,
      trace_fderiv_smul (hχ.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)]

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
  obtain ⟨ψi, ηi, hψi, hηi, hdivi⟩ := exists_divergence_smul_eq φ hφ hχ hχ₀ hχ₁ hWi
  obtain ⟨ψo, ηo, hψo, hηo, hdivo⟩ := exists_divergence_smul_eq φ hφ
    (contDiff_const.sub hχ) (fun x ↦ sub_nonneg.mpr (hχ₁ x))
    (fun x ↦ sub_le_self _ (hχ₀ x)) hWo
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

private theorem setLIntegral_enorm_sub_indicator_mul_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {W A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (g : X → ℝ≥0∞) :
    (∫⁻ x in W, g x * ‖B.indicator (1 : X → ℝ) x - A.indicator (1 : X → ℝ) x‖ₑ ∂μ) =
      ∫⁻ x in W ∩ (A ∆ B), g x ∂μ := by
  classical
  calc
    _ = ∫⁻ x in W, (A ∆ B).indicator g x ∂μ := by
      apply lintegral_congr
      intro x
      by_cases hxa : x ∈ A <;> by_cases hxb : x ∈ B <;>
        simp [mem_symmDiff, hxa, hxb]
    _ = _ := by rw [setLIntegral_indicator (hA.symmDiff hB), inter_comm]

variable [μ.IsAddHaarMeasure] {W : Opens E}

/-- A locally integrable function has a superlevel set at a level in `(0,1)` whose
perimeter is bounded by the total variation of the function. -/
theorem exists_perimeter_setOf_lt_le_totalVariationOn {f : E → ℝ}
    (hf : LocallyIntegrableOn f W μ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, perimeter μ W {x | t < f x} ≤ totalVariationOn μ W f := by
  have hvol : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; norm_num
  obtain ⟨t, ht, h⟩ := exists_le_setLAverage (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun t ↦ perimeter μ W {x | t < f x}) (by simp [hvol]) (by simp [hvol])
    (measurable_perimeter_setOf_lt hf.aestronglyMeasurable.aemeasurable).aemeasurable
  rw [setLAverage_eq, hvol, div_one] at h
  exact ⟨t, ht, h.trans ((setLIntegral_le_lintegral _ _).trans_eq
    (totalVariationOn_eq_lintegral_perimeter hf).symm)⟩

private theorem exists_perimeter_splice_le_totalVariationOn {A B : Set E} {χ : E → ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hχ : Measurable χ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1) :
    ∃ C : Set E, MeasurableSet C ∧
      C ∩ {x | χ x = 0} = A ∩ {x | χ x = 0} ∧
      C ∩ {x | χ x = 1} = B ∩ {x | χ x = 1} ∧
      A ∩ B ⊆ C ∧ C ⊆ A ∪ B ∧
      perimeter μ W C ≤ totalVariationOn μ W
        (fun x ↦ χ x * B.indicator (1 : E → ℝ) x + (1 - χ x) * A.indicator (1 : E → ℝ) x) := by
  classical
  let f (x : E) := χ x * B.indicator (1 : E → ℝ) x + (1 - χ x) * A.indicator (1 : E → ℝ) x
  have hm : Measurable f := (hχ.mul (measurable_const.indicator hB)).add
    ((measurable_const.sub hχ).mul (measurable_const.indicator hA))
  have hf : LocallyIntegrableOn f W μ := by
    refine (locallyIntegrableOn_const (1 : ℝ)).mono hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_le]
    by_cases hxa : x ∈ A <;> by_cases hxb : x ∈ B <;>
      simp [f, hxa, hxb] <;> constructor <;> linarith [hχ₀ x, hχ₁ x]
  obtain ⟨t, ht, hperim⟩ := exists_perimeter_setOf_lt_le_totalVariationOn hf
  refine ⟨{x | t < f x}, measurableSet_lt measurable_const hm, ?_, ?_, ?_, ?_, hperim⟩
  · ext x
    change (t < f x ∧ χ x = 0) ↔ x ∈ A ∧ χ x = 0
    by_cases h₀ : χ x = 0 <;> by_cases hxa : x ∈ A <;>
      simp [f, h₀, hxa, ht.2, not_lt.mpr ht.1.le]
  · ext x
    change (t < f x ∧ χ x = 1) ↔ x ∈ B ∧ χ x = 1
    by_cases h₁ : χ x = 1 <;> by_cases hxb : x ∈ B <;>
      simp [f, h₁, hxb, ht.2, not_lt.mpr ht.1.le]
  · intro x hx
    change t < f x
    simpa [f, hx.1, hx.2] using ht.2
  · intro x hx
    by_contra hx'
    obtain ⟨hna, hnb⟩ := not_or.mp hx'
    change t < f x at hx
    simp [f, hna, hnb, not_lt.mpr ht.1.le] at hx

/-- Splice `B` into `A` through a smooth cutoff with controlled relative perimeter.
The perimeter cost of the transition is the cutoff gradient integrated over the
symmetric difference of the two inputs. The splice can differ from `A` only within
the support of the cutoff, so a compactly supported cutoff gives a compact modification. -/
theorem exists_perimeter_splice_le {A B : Set E} {χ : E → ℝ} {Wi Wo : Opens E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1)
    (hWi : tsupport χ ∩ W ⊆ Wi) (hWo : tsupport (fun x ↦ 1 - χ x) ∩ W ⊆ Wo) :
    ∃ C : Set E, MeasurableSet C ∧
      C ∩ {x | χ x = 0} = A ∩ {x | χ x = 0} ∧
      C ∩ {x | χ x = 1} = B ∩ {x | χ x = 1} ∧
      A ∩ B ⊆ C ∧ C ⊆ A ∪ B ∧
      C ∆ A ⊆ (A ∆ B) ∩ tsupport χ ∧
      perimeter μ W C ≤ perimeter μ Wi B + perimeter μ Wo A +
        ∫⁻ x in (W : Set E) ∩ (A ∆ B), ‖fderiv ℝ χ x‖ₑ ∂μ := by
  obtain ⟨C, hC, hzero, hone, hsub, hsup, hperim⟩ :=
    exists_perimeter_splice_le_totalVariationOn (μ := μ) (W := W) hA hB
      hχ.continuous.measurable hχ₀ hχ₁
  have hdiff : C ∆ A ⊆ (A ∆ B) ∩ tsupport χ := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rcases mem_symmDiff.mp hx with ⟨hxC, hxA⟩ | ⟨hxA, hxC⟩
      · exact mem_symmDiff.mpr (.inr ⟨(hsup hxC).resolve_left hxA, hxA⟩)
      · exact mem_symmDiff.mpr (.inl ⟨hxA, fun hxB ↦ hxC (hsub ⟨hxA, hxB⟩)⟩)
    · apply subset_tsupport χ
      intro hx₀
      have heq := Set.ext_iff.mp hzero x
      simp only [mem_inter_iff, mem_ofPred_eq, hx₀, and_true] at heq
      simp [mem_symmDiff, heq] at hx
  refine ⟨C, hC, hzero, hone, hsub, hsup, hdiff, hperim.trans ?_⟩
  have hvar := totalVariationOn_splice_le hχ hχ₀ hχ₁ hWi hWo
    (locallyIntegrableOn_indicator_const (μ := μ) (t := A) hA.nullMeasurableSet (1 : ℝ))
    (locallyIntegrableOn_indicator_const (μ := μ) (t := B) hB.nullMeasurableSet (1 : ℝ))
  rw [← setLIntegral_enorm_sub_indicator_mul_eq hA hB (fun x ↦ ‖fderiv ℝ χ x‖ₑ)]
  simpa only [perimeter_def, Pi.one_def] using hvar

end TauCeti
