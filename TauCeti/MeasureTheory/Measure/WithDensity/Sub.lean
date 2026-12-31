/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.MeasureTheory.Integral.Lebesgue.Sub

/-!
# The excess of one measure with density over another

For two measures with densities `f` and `g` relative to the same measure `μ`, the difference of
their values on a set is at most the integral of the truncated difference `f - g`. No finiteness is
assumed, and the set need not be measurable. When `g` has a finite integral over `{g < f}`, the
bound is attained on that set, and the integral of `f - g` is the largest excess over measurable
sets. A part `ρ` singular to `μ` adds its whole mass to the largest excess when it is added to the
first measure, and changes nothing when it is added to the second.

## Main results

* `MeasureTheory.withDensity_apply_sub_le_lintegral`:
  `μ.withDensity f A - μ.withDensity g A ≤ ∫⁻ (f - g) dμ`;
* `MeasureTheory.withDensity_apply_eq_lintegral_sub_add`:
  `μ.withDensity f A = ∫⁻ (f - g) dμ + μ.withDensity g A` when `A` is almost everywhere equal to
  `{g < f}`;
* `MeasureTheory.iSup_withDensity_add_sub_withDensity`: the largest excess of `μ.withDensity f + ρ`
  over `μ.withDensity g` is `∫⁻ (f - g) dμ + ρ univ`, for `ρ` singular to `μ`;
* `MeasureTheory.iSup_withDensity_sub_withDensity_add`: the largest excess of `μ.withDensity g` over
  `μ.withDensity f + ρ` is `∫⁻ (g - f) dμ`, for `ρ` singular to `μ`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ ρ : Measure α} {f g : α → ℝ≥0∞}

/-- On any set, the excess of the measure with density `f` over the measure with density `g` is at
most the integral of the truncated difference `f - g`. Only `g` has to be almost everywhere
measurable. -/
theorem withDensity_apply_sub_le_lintegral (hg : AEMeasurable g μ) (A : Set α) :
    μ.withDensity f A - μ.withDensity g A ≤ ∫⁻ x, f x - g x ∂μ := by
  -- Enlarge `A` to a measurable set of the same mass for the density `g`.
  set B := toMeasurable (μ.withDensity g) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  calc μ.withDensity f A - μ.withDensity g A
      ≤ μ.withDensity f B - μ.withDensity g B := by
        rw [measure_toMeasurable]
        exact tsub_le_tsub_right (measure_mono (subset_toMeasurable _ A)) _
    _ ≤ ∫⁻ x in B, f x - g x ∂μ := by
        rw [withDensity_apply f hB, withDensity_apply g hB]
        exact lintegral_sub_le' _ _ hg.restrict
    _ ≤ ∫⁻ x, f x - g x ∂μ := setLIntegral_le_lintegral _ _

/-- On a measurable event equal almost everywhere to `{g < f}`, the measure with density `f` exceeds
the measure with density `g` by exactly the integral of the truncated difference `f - g`. -/
theorem withDensity_apply_eq_lintegral_sub_add (hf : Measurable f) (hg : Measurable g)
    {A : Set α} (hA : MeasurableSet A) (hAt : A =ᵐ[μ] {x | g x < f x}) :
    μ.withDensity f A = ∫⁻ x, f x - g x ∂μ + μ.withDensity g A := by
  rw [withDensity_apply f hA, withDensity_apply g hA, setLIntegral_congr hAt,
    setLIntegral_congr hAt, lintegral_tsub_add_setLIntegral_setOf_lt hf hg]

/-- The largest excess over measurable events of a measure with density `f` relative to `μ` and
singular part `ρ` over a measure with density `g`: the singular part counts in full, and the rest
is the integral of the truncated difference `f - g`. The density `g` only has to be integrable over
`{g < f}`. -/
theorem iSup_withDensity_add_sub_withDensity (hf : Measurable f) (hg : Measurable g)
    (hg_fin : ∫⁻ x in {x | g x < f x}, g x ∂μ ≠ ∞) (hρ : ρ ⟂ₘ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), (μ.withDensity f + ρ) A - μ.withDensity g A) =
      ∫⁻ x, f x - g x ∂μ + ρ univ := by
  refine le_antisymm (iSup₂_le fun A _ ↦ ?_) ?_
  · exact add_tsub_le_tsub_add.trans
      (add_le_add (withDensity_apply_sub_le_lintegral hg.aemeasurable A)
        (measure_mono (subset_univ A)))
  · -- The supremum is attained at the union of `{g < f}` with a set carrying `ρ`.
    set t := {x | g x < f x}
    have hm : MeasurableSet (t ∪ hρ.nullSetᶜ) :=
      (measurableSet_lt hg hf).union hρ.measurableSet_nullSet.compl
    have hA : (t ∪ hρ.nullSetᶜ : Set α) =ᵐ[μ] t :=
      union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hρ.measure_compl_nullSet)
    have hρA : ρ (t ∪ hρ.nullSetᶜ) = ρ univ := by
      refine measure_congr (ae_eq_univ.2 (measure_mono_null ?_ hρ.measure_nullSet))
      rw [compl_union, compl_compl]
      exact inter_subset_right
    refine le_iSup₂_of_le (t ∪ hρ.nullSetᶜ) hm ?_
    have hfin : μ.withDensity g (t ∪ hρ.nullSetᶜ) ≠ ∞ := by
      rwa [withDensity_apply g hm, setLIntegral_congr hA]
    rw [_root_.add_apply, hρA, withDensity_apply_eq_lintegral_sub_add hf hg hm hA,
      add_right_comm, ENNReal.add_sub_cancel_right hfin]

/-- The largest excess over measurable events of a measure with density `g` relative to `μ` over a
measure with density `f` and singular part `ρ`: the singular part does not contribute, and the
excess is the integral of the truncated difference `g - f`. The density `f` only has to be
integrable over `{f < g}`. -/
theorem iSup_withDensity_sub_withDensity_add (hf : Measurable f) (hg : Measurable g)
    (hf_fin : ∫⁻ x in {x | f x < g x}, f x ∂μ ≠ ∞) (hρ : ρ ⟂ₘ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ.withDensity g A - (μ.withDensity f + ρ) A) =
      ∫⁻ x, g x - f x ∂μ := by
  refine le_antisymm (iSup₂_le fun A _ ↦ ?_) ?_
  · -- Discarding `ρ` increases the excess, which leaves the case of two densities.
    exact (tsub_le_tsub_left le_self_add _).trans
      (withDensity_apply_sub_le_lintegral hf.aemeasurable A)
  · -- The supremum is attained on `{f < g}`, outside a set carrying `ρ`.
    set t := {x | f x < g x}
    have hm : MeasurableSet (t ∩ hρ.nullSet) :=
      (measurableSet_lt hf hg).inter hρ.measurableSet_nullSet
    have hA : (t ∩ hρ.nullSet : Set α) =ᵐ[μ] t :=
      inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hρ.measure_compl_nullSet)
    have hρA : ρ (t ∩ hρ.nullSet) = 0 := measure_mono_null inter_subset_right hρ.measure_nullSet
    have hfin : μ.withDensity f (t ∩ hρ.nullSet) ≠ ∞ := by
      rwa [withDensity_apply f hm, setLIntegral_congr hA]
    refine le_iSup₂_of_le (t ∩ hρ.nullSet) hm ?_
    rw [_root_.add_apply, hρA, add_zero, withDensity_apply_eq_lintegral_sub_add hg hf hm hA,
      ENNReal.add_sub_cancel_right hfin]

end MeasureTheory
