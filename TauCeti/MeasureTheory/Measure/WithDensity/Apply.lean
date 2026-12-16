/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Evaluating a weighted measure on arbitrary sets

An almost everywhere measurable density gives the set lower integral on every set for
an arbitrary reference measure. A common measurable superset of the given set preserves
the measure of its intersection with every fibre of every simple approximant of the density.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- For an almost everywhere measurable density, its weighted measure on any set equals the
lower integral of the density against the restricted measure. -/
theorem withDensity_apply_of_aemeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (s : Set α) :
    μ.withDensity f s = ∫⁻ x in s, f x ∂μ := by
  classical
  rw [withDensity_congr_ae hf.ae_eq_mk, lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)]
  let g := hf.mk f
  let a := SimpleFunc.eapprox g
  let B (n : ℕ) (r : (a n).range) : Set α := (a n) ⁻¹' {(r : ℝ≥0∞)}
  let U (n : ℕ) (r : (a n).range) := (B n r)ᶜ ∪ toMeasurable μ (s ∩ B n r)
  let t := ⋂ n, ⋂ r, U n r
  have hB (n : ℕ) (r : (a n).range) : MeasurableSet (B n r) :=
    (a n).measurableSet_preimage _
  have htm : MeasurableSet t := MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun r ↦ (hB n r).compl.union (measurableSet_toMeasurable _ _)
  have hst : s ⊆ t := by
    refine subset_iInter fun n ↦ subset_iInter fun r x hx ↦ ?_
    by_cases hxB : x ∈ B n r
    · exact Or.inr (subset_toMeasurable _ _ ⟨hx, hxB⟩)
    · exact Or.inl hxB
  have hmass (n : ℕ) (r : (a n).range) : μ (B n r ∩ t) = μ (B n r ∩ s) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ hst))
    have htU : t ⊆ U n r := (iInter_subset _ n).trans (iInter_subset _ r)
    calc
      μ (B n r ∩ t) ≤ μ (toMeasurable μ (s ∩ B n r)) := measure_mono fun x hx ↦
        (htU hx.2).resolve_left (fun hn ↦ hn hx.1)
      _ = μ (B n r ∩ s) := by rw [measure_toMeasurable, inter_comm]
  refine le_antisymm ((measure_mono hst).trans ?_) (withDensity_apply_le _ _)
  rw [withDensity_apply _ htm, lintegral_eq_iSup_eapprox_lintegral hf.measurable_mk,
    lintegral_eq_iSup_eapprox_lintegral hf.measurable_mk]
  refine iSup_mono fun n ↦ le_of_eq (Finset.sum_congr rfl fun r hr ↦ ?_)
  have h := hmass n ⟨r, hr⟩
  rw [Measure.restrict_apply ((a n).measurableSet_preimage _),
    Measure.restrict_apply ((a n).measurableSet_preimage _), h]

end MeasureTheory
