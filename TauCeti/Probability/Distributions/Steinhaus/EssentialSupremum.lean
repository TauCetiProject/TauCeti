/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# Essential suprema of independent phase sums

The essential supremum of a finite vector sum with independent uniform phases is the
supremum over all deterministic phase tuples. In particular, for scalar coefficients it
is their ℓ¹ norm. Although an exactly aligning tuple can have probability zero, every
neighborhood of it has positive probability. These endpoint identities complement the
finite-moment comparisons for random sums.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §6.1, pp. 12–14.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι X : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The essential supremum of a finite independent phase sum is its supremum over all
phase tuples, also for an incomplete ambient normed space. -/
theorem IndependentPhases.eLpNorm_sum_smul_top_eq_iSup
    {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) [SeminormedAddCommGroup X] [NormedSpace ℂ X] (x : ι → X) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) ∞ μ =
      ⨆ z : ι → Circle, ‖∑ i, (z i : ℂ) • x i‖ₑ := by
  have := hr.independent.isProbabilityMeasure
  let R : Ω → (ι → Circle) := fun ω i ↦ r i ω
  let ν := μ.map R
  have hR : Measurable R := Measurable.of_eval hr.measurable
  have : ν.IsMulLeftInvariant := ⟨fun z ↦ by
    calc
      ν.map (z * ·) = μ.map (fun ω i ↦ z i * r i ω) := by
        rw [Measure.map_map (measurable_const_mul z) hR]
        rfl
      _ = ν := hr.map_mul_eq z⟩
  have : ν.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  let S : (ι → Circle) → X := fun z ↦ ∑ i, (z i : ℂ) • x i
  have hS : Continuous S := by fun_prop
  have hmap := eLpNorm_map_measure (μ := μ) (p := ∞)
    hS.aestronglyMeasurable hR.aemeasurable
  simp only [Function.comp_def, S, R] at hmap
  rw [← hmap, eLpNorm_exponent_top hS.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm,
    essSup_eq_iSup_support _ hS.eNorm.lowerSemicontinuous Measure.support_mem_ae,
    Measure.support_eq_univ]
  simp only [Set.mem_univ, iSup_pos, S]

/-- The scalar essential supremum of an independent phase sum is the sum of the
coefficient moduli. Empty families and zero coefficients are included. -/
theorem IndependentPhases.eLpNorm_sum_mul_top_eq_sum_nnnorm
    {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (x : ι → ℂ) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) * x i) ∞ μ = ∑ i, (‖x i‖₊ : ℝ≥0∞) := by
  have h := hr.eLpNorm_sum_smul_top_eq_iSup x
  simp only [smul_eq_mul] at h
  rw [h]
  apply le_antisymm
  · refine iSup_le fun z ↦ (eNorm_sum_le _ _).trans_eq ?_
    simp [eNorm_eq_nnNorm]
  · let z : ι → Circle := fun i ↦ Circle.exp (-Complex.arg (x i))
    have hz : (∑ i, (z i : ℂ) * x i) = ((∑ i, ‖x i‖ : ℝ) : ℂ) := by
      simp only [z, Circle.exp_neg_arg_mul_self, Complex.ofReal_sum]
    have hn : ‖∑ i, (z i : ℂ) * x i‖ₑ = ∑ i, (‖x i‖₊ : ℝ≥0∞) := by
      rw [hz, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg _]
      simp only [ofReal_norm, eNorm_eq_nnNorm]
    exact hn ▸ le_iSup (fun z : ι → Circle ↦ ‖∑ i, (z i : ℂ) * x i‖ₑ) z

end TauCeti
