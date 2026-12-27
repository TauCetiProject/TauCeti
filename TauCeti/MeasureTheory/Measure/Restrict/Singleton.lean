/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Restricting a measure to a point or its complement

Mathlib's `MeasureTheory.Measure.restrict_singleton` writes the restriction of a measure to a
point `x` as `μ {x} • Measure.dirac x`. When the mass `μ {x}` is finite and nonzero, normalizing
that restriction therefore gives the Dirac mass at `x`
(`MeasureTheory.Measure.inv_smul_restrict_singleton`).

If `{x}` is not measurable, restriction to its complement leaves the measure unchanged
(`MeasureTheory.Measure.restrict_compl_singleton_of_not_measurableSet`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- The restriction of a measure to a point of finite, nonzero mass, normalized to total mass
one, is the Dirac mass at that point. -/
theorem inv_smul_restrict_singleton {α : Type*} [MeasurableSpace α] (μ : Measure α) {x : α}
    (h0 : μ {x} ≠ 0) (hT : μ {x} ≠ ∞) : (μ {x})⁻¹ • μ.restrict {x} = dirac x := by
  rw [restrict_singleton, smul_smul, ENNReal.inv_mul_cancel h0 hT, one_smul]

/-- Restriction to the complement of a nonmeasurable singleton leaves the measure unchanged. -/
@[simp]
theorem restrict_compl_singleton_of_not_measurableSet {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {a : α} (ha : ¬ MeasurableSet ({a} : Set α)) :
    μ.restrict {a}ᶜ = μ := by
  refine Measure.ext fun s hs ↦ ?_
  rw [restrict_apply hs, ← Set.sdiff_eq]
  refine le_antisymm (measure_mono Set.sdiff_subset) ?_
  have hsub := Set.sdiff_subset_comm.mp (subset_toMeasurable μ (s \ {a}))
  have hne : s \ toMeasurable μ (s \ {a}) ≠ {a} :=
    fun h ↦ ha (h ▸ hs.diff (measurableSet_toMeasurable μ _))
  have h := Set.sdiff_eq_empty.mp ((Set.subset_singleton_iff_eq.mp hsub).resolve_right hne)
  exact (measure_mono h).trans_eq (measure_toMeasurable _)

end MeasureTheory.Measure
