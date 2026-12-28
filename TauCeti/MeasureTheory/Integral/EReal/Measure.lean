/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.EReal.Basic

/-!
# Integrals of extended-real functions as functions of the measure

For `f : α → EReal`, `MeasureTheory.erealIntegral μ f` is the difference `∫⁻ f⁺ - ∫⁻ f⁻`, computed
in `EReal`. This file describes how it depends on the measure `μ`: it is additive, homogeneous
under finite scalars, and compatible with images of measures; the integral against a Dirac measure
is the value at the point.

Additivity in the measure needs no hypothesis on `f`, in contrast to additivity in the function: if
the negative part of `f` has infinite lower integral for one of the two measures, both sides are
`⊥`. Homogeneity fails for the scalar `∞`: if `f` has integral `1` as the difference `2 - 1`, its
integral against `∞ • μ` is `⊤ - ⊤ = ⊥`.

## Main statements

* `MeasureTheory.erealIntegral_add_measure`, `MeasureTheory.erealIntegral_finsetSum_measure`:
  additivity in the measure.
* `MeasureTheory.erealIntegral_add_compl`: the integral is the sum of the integrals over a
  measurable set and over its complement.
* `MeasureTheory.erealIntegral_smul_measure`: homogeneity in the measure.
* `MeasureTheory.erealIntegral_map`: the change of variables formula.
* `MeasureTheory.erealIntegral_dirac`: the integral against a Dirac measure.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Gaëtan Serré: file
`Statlib/ForMathlib/MeasureTheory/Integral/EReal/EIntegral.lean` by Gaëtan Serré and Rémy Degenne,
declarations `eintegral_add_measure`, `eintegral_add_compl`, `eintegral_smul_measure`,
`eintegral_map'`, `eintegral_dirac` and `eintegral_dirac'`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α}

/-- The integral of an extended-real function is additive in the measure. No hypothesis on the
function is needed. -/
theorem erealIntegral_add_measure (μ ν : Measure α) (f : α → EReal) :
    erealIntegral (μ + ν) f = erealIntegral μ f + erealIntegral ν f := by
  simp only [erealIntegral_def, lintegral_add_measure, EReal.coe_ennreal_add]
  exact EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _))
    (.inr (EReal.coe_ennreal_ne_bot _))

/-- The integral of an extended-real function against a finite sum of measures is the sum of the
integrals. -/
theorem erealIntegral_finsetSum_measure {ι : Type*} (s : Finset ι) (μ : ι → Measure α)
    (f : α → EReal) :
    erealIntegral (∑ i ∈ s, μ i) f = ∑ i ∈ s, erealIntegral (μ i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, erealIntegral_add_measure, ih]

/-- The integral of an extended-real function is the sum of its integrals over a measurable set and
over the complement of this set. -/
theorem erealIntegral_add_compl {s : Set α} (hs : MeasurableSet s) (f : α → EReal) :
    erealIntegral (μ.restrict s) f + erealIntegral (μ.restrict sᶜ) f = erealIntegral μ f := by
  rw [← erealIntegral_add_measure, Measure.restrict_add_restrict_compl hs]

/-- The integral of an extended-real function against a finite multiple of a measure. For `c = ∞`
the equality can fail: if the positive and negative parts of `f` have lower integrals `2` and `1`,
the left side is `⊥` and the right side is `⊤`. -/
theorem erealIntegral_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (μ : Measure α) (f : α → EReal) :
    erealIntegral (c • μ) f = c * erealIntegral μ f := by
  simp only [erealIntegral_def, lintegral_smul_measure, smul_eq_mul, EReal.coe_ennreal_mul]
  exact (EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg c)
    (EReal.coe_ennreal_eq_top_iff.not.2 hc)).symm

/-- **Change of variables.** The integral of an extended-real function against the image of a
measure. See `MeasurableEmbedding.erealIntegral_map` for a version without measurability of the
function. -/
theorem erealIntegral_map {g : α → β} {f : β → EReal} (hf : AEMeasurable f (μ.map g))
    (hg : AEMeasurable g μ) : erealIntegral (μ.map g) f = erealIntegral μ (fun x ↦ f (g x)) := by
  have hneg := lintegral_map' hf.neg.ereal_toENNReal hg
  simp only [Pi.neg_apply] at hneg
  rw [erealIntegral_def, erealIntegral_def, lintegral_map' hf.ereal_toENNReal hg, hneg]

/-- The integral against a Dirac measure is the value at the point, for a measurable function. -/
theorem erealIntegral_dirac' (a : α) {f : α → EReal} (hf : Measurable f) :
    erealIntegral (Measure.dirac a) f = f a := by
  have hneg := lintegral_dirac' a hf.neg.ereal_toENNReal
  simp only [Pi.neg_apply] at hneg
  rw [erealIntegral_def, lintegral_dirac' a hf.ereal_toENNReal, hneg]
  rcases le_total (f a) 0 with h | h <;> simp [h]

/-- The integral against a Dirac measure is the value at the point. -/
@[simp]
theorem erealIntegral_dirac [MeasurableSingletonClass α] (a : α) (f : α → EReal) :
    erealIntegral (Measure.dirac a) f = f a := by
  rw [erealIntegral_def, lintegral_dirac, lintegral_dirac]
  rcases le_total (f a) 0 with h | h <;> simp [h]

end MeasureTheory
