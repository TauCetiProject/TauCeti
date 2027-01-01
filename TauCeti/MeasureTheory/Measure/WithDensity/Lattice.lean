/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The infimum of two measures with densities

The infimum `μ ⊓ ν` of two measures is the largest measure below both, the part that they share.
For two measures with densities `f` and `g` relative to the same measure, it is the measure whose
density is the pointwise minimum of `f` and `g`. No finiteness is assumed.

## Main results

* `MeasureTheory.withDensity_inf`: `μ.withDensity (f ⊓ g) = μ.withDensity f ⊓ μ.withDensity g`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}

/-- The infimum of two measures with densities `f` and `g` relative to `μ` has density `f ⊓ g`, the
pointwise minimum. The densities only have to be almost everywhere measurable. -/
theorem withDensity_inf (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    μ.withDensity (f ⊓ g) = μ.withDensity f ⊓ μ.withDensity g := by
  -- Replace the densities by measurable representatives.
  wlog h : Measurable f ∧ Measurable g generalizing f g
  · rw [withDensity_congr_ae (hf.ae_eq_mk.inf hg.ae_eq_mk), withDensity_congr_ae hf.ae_eq_mk,
      withDensity_congr_ae hg.ae_eq_mk]
    exact this hf.measurable_mk.aemeasurable hg.measurable_mk.aemeasurable
      ⟨hf.measurable_mk, hg.measurable_mk⟩
  refine le_antisymm (le_inf (withDensity_mono (ae_of_all _ fun _ ↦ inf_le_left))
    (withDensity_mono (ae_of_all _ fun _ ↦ inf_le_right))) ?_
  have ht : MeasurableSet {x | f x ≤ g x} := measurableSet_le h.1 h.2
  -- On `{f ≤ g}` compare with the measure of density `f`, and on the complement with the other.
  rw [← Measure.restrict_add_restrict_compl (μ := μ.withDensity f ⊓ μ.withDensity g) ht,
    ← Measure.restrict_add_restrict_compl (μ := μ.withDensity (f ⊓ g)) ht]
  refine add_le_add ((Measure.restrict_mono_measure inf_le_left _).trans ?_)
    ((Measure.restrict_mono_measure inf_le_right _).trans ?_)
  · rw [restrict_withDensity ht, restrict_withDensity ht]
    exact withDensity_mono (ae_restrict_of_forall_mem ht fun x hx ↦ le_inf le_rfl hx)
  · rw [restrict_withDensity ht.compl, restrict_withDensity ht.compl]
    exact withDensity_mono (ae_restrict_of_forall_mem ht.compl fun x hx ↦
      le_inf (not_le.1 hx).le le_rfl)

end MeasureTheory
