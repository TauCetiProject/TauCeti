/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Multiplication
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Splicing sets of finite perimeter

A smooth interpolation of indicators has variation bounded by the regional variations
and a cutoff-gradient error involving their difference. Coarea selects a level of the
interpolated indicators that controls the relative perimeter and gives exact agreement
with each input wherever the corresponding cutoff is one.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, §§13.1 and 16.1
  (coarea and comparison sets). The smooth interpolation below combines the BV product rule
  with selection of a coarea level.
-/

public section

open MeasureTheory Function Set TopologicalSpace TestFunction
open scoped ContDiff Distributions ENNReal symmDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

variable [μ.IsAddHaarMeasure] {W : Opens E}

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
    simp only [mem_inter_iff, mem_ofPred_eq]
    by_cases h₀ : χ x = 0 <;> by_cases hxa : x ∈ A <;>
      simp [f, h₀, hxa, ht.2, not_lt.mpr ht.1.le]
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    by_cases h₁ : χ x = 1 <;> by_cases hxb : x ∈ B <;>
      simp [f, h₁, hxb, ht.2, not_lt.mpr ht.1.le]
  · intro x hx
    rw [mem_ofPred_eq]
    simpa [f, hx.1, hx.2] using ht.2
  · intro x hx
    by_contra hx'
    obtain ⟨hna, hnb⟩ := not_or.mp hx'
    simp only [mem_ofPred_eq] at hx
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
  rw [← setLIntegral_mul_enorm_indicator_sub_indicator hA hB (fun x ↦ ‖fderiv ℝ χ x‖ₑ)]
  simpa only [perimeter_def, Pi.one_def] using hvar

end TauCeti
