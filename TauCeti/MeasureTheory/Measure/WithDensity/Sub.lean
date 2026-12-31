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
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# The excess of one measure with density over another

For two measures with densities `f` and `g` relative to the same measure `μ`, the difference of
their values on a set is at most the integral of the truncated difference `f - g`. No finiteness is
assumed, and the set need not be measurable. When `g` has a finite integral over `{g < f}`, the
bound is attained on that set, and the integral of `f - g` is the largest excess over measurable
sets. Without this condition, the values on `{g < f}` still satisfy an additive identity. A part `ρ`
singular to `μ` adds its whole mass to the largest excess when it is added to the first measure, and
changes nothing when it is added to the second.

## Main results

* `MeasureTheory.withDensity_apply_sub_le_lintegral`:
  `μ.withDensity f A - μ.withDensity g A ≤ ∫⁻ (f - g) dμ`;
* `MeasureTheory.withDensity_apply_eq_lintegral_sub_add`:
  `μ.withDensity f A = ∫⁻ (f - g) dμ + μ.withDensity g A` when `A` is almost everywhere equal to
  `{g < f}`;
* `MeasureTheory.iSup_withDensity_add_sub_withDensity`: the largest excess of `μ.withDensity f + ρ`
  over `μ.withDensity g` is `∫⁻ (f - g) dμ + ρ univ`, for `ρ` singular to `μ`, when the integral of
  `g` over `{g < f}` is finite;
* `MeasureTheory.iSup_withDensity_sub_withDensity_add`: the largest excess of `μ.withDensity g` over
  `μ.withDensity f + ρ` is `∫⁻ (g - f) dμ`, for `ρ` singular to `μ`, when the integral of `f` over
  `{f < g}` is finite.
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
  -- It is enough to bound the excess on measurable sets.
  refine tsub_le_iff_left.2 (measure_le_add_of_iSup_sub_le (iSup₂_le fun B hB ↦ ?_) A)
  rw [withDensity_apply f hB, withDensity_apply g hB]
  exact (lintegral_sub_le' _ _ hg.restrict).trans (setLIntegral_le_lintegral _ _)

/-- For almost everywhere measurable `f` and `g`, on a set equal almost everywhere to `{g < f}`, the
mass for the density `f` is the integral of the truncated difference `f - g` plus the mass for the
density `g`. Both masses may be infinite, and the set need not be measurable. -/
theorem withDensity_apply_eq_lintegral_sub_add (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {A : Set α} (hAt : A =ᵐ[μ] {x | g x < f x}) :
    μ.withDensity f A = ∫⁻ x, f x - g x ∂μ + μ.withDensity g A := by
  have hA : NullMeasurableSet A μ := (nullMeasurableSet_lt hg hf).congr hAt.symm
  rw [withDensity_apply₀ f hA, withDensity_apply₀ g hA, setLIntegral_congr hAt,
    setLIntegral_congr hAt, lintegral_tsub_add_setLIntegral_setOf_lt hf hg]

/-- The largest excess over measurable events of a measure with density `f` relative to `μ` and
singular part `ρ` over a measure with density `g`: the singular part counts in full, and the rest
is the integral of the truncated difference `f - g`. The densities have to be almost everywhere
measurable, and the integral of `g` over `{g < f}` has to be finite. -/
theorem iSup_withDensity_add_sub_withDensity (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hg_fin : ∫⁻ x in {x | g x < f x}, g x ∂μ ≠ ∞) (hρ : ρ ⟂ₘ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), (μ.withDensity f + ρ) A - μ.withDensity g A) =
      ∫⁻ x, f x - g x ∂μ + ρ univ := by
  refine le_antisymm (iSup₂_le fun A _ ↦ ?_) ?_
  · rw [_root_.add_apply]
    exact add_tsub_le_tsub_add.trans
      (add_le_add (withDensity_apply_sub_le_lintegral hg A) (measure_mono (subset_univ A)))
  · -- Up to a null set, the supremum is attained at the union of `{g < f}` and a set carrying `ρ`.
    obtain ⟨t, -, htm, ht⟩ := (nullMeasurableSet_lt hg hf).exists_measurable_subset_ae_eq
    have hm : MeasurableSet (t ∪ hρ.nullSetᶜ) :=
      htm.union hρ.measurableSet_nullSet.compl
    have hA : (t ∪ hρ.nullSetᶜ : Set α) =ᵐ[μ] {x | g x < f x} :=
      (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hρ.measure_compl_nullSet)).trans ht
    have hρA : ρ (t ∪ hρ.nullSetᶜ) = ρ univ := by
      refine measure_congr (ae_eq_univ.2 (measure_mono_null ?_ hρ.measure_nullSet))
      rw [compl_union, compl_compl]
      exact inter_subset_right
    refine le_iSup₂_of_le (t ∪ hρ.nullSetᶜ) hm ?_
    have hfin : μ.withDensity g (t ∪ hρ.nullSetᶜ) ≠ ∞ := by
      rwa [withDensity_apply g hm, setLIntegral_congr hA]
    rw [_root_.add_apply, hρA, withDensity_apply_eq_lintegral_sub_add hf hg hA,
      add_right_comm, ENNReal.add_sub_cancel_right hfin]

/-- The largest excess over measurable events of a measure with density `g` relative to `μ` over a
measure with density `f` and singular part `ρ`: the singular part does not contribute, and the
excess is the integral of the truncated difference `g - f`. The densities have to be almost
everywhere measurable, and the integral of `f` over `{f < g}` has to be finite. -/
theorem iSup_withDensity_sub_withDensity_add (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_fin : ∫⁻ x in {x | f x < g x}, f x ∂μ ≠ ∞) (hρ : ρ ⟂ₘ μ) :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ.withDensity g A - (μ.withDensity f + ρ) A) =
      ∫⁻ x, g x - f x ∂μ := by
  refine le_antisymm (iSup₂_le fun A _ ↦ ?_) ?_
  · -- Discarding `ρ` increases the excess, which leaves the case of two densities.
    rw [_root_.add_apply]
    exact (tsub_le_tsub_left le_self_add _).trans
      (withDensity_apply_sub_le_lintegral hf A)
  · -- The supremum is attained on `{f < g}`, up to a null set, outside a set carrying `ρ`.
    obtain ⟨t, -, htm, ht⟩ := (nullMeasurableSet_lt hf hg).exists_measurable_subset_ae_eq
    have hm : MeasurableSet (t ∩ hρ.nullSet) :=
      htm.inter hρ.measurableSet_nullSet
    have hA : (t ∩ hρ.nullSet : Set α) =ᵐ[μ] {x | f x < g x} :=
      (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hρ.measure_compl_nullSet)).trans ht
    have hρA : ρ (t ∩ hρ.nullSet) = 0 := measure_mono_null inter_subset_right hρ.measure_nullSet
    have hfin : μ.withDensity f (t ∩ hρ.nullSet) ≠ ∞ := by
      rwa [withDensity_apply f hm, setLIntegral_congr hA]
    refine le_iSup₂_of_le (t ∩ hρ.nullSet) hm ?_
    rw [_root_.add_apply, hρA, add_zero, withDensity_apply_eq_lintegral_sub_add hg hf hA,
      ENNReal.add_sub_cancel_right hfin]

end MeasureTheory
