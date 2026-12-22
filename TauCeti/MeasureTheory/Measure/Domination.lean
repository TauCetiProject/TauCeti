/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Measure domination on a generating algebra

If a finite measure dominates another measure on a generating set algebra, it dominates
it on the entire σ-algebra. The proof approximates each measurable set by a set in the
algebra, using the sum of the two measures to control both approximation errors.
-/

open scoped ENNReal symmDiff

namespace MeasureTheory.Measure

/-- Domination by a finite measure can be checked on a generating algebra. -/
public theorem le_of_generateFrom_isSetAlgebra {α : Type*} [m : MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] {𝒜 : Set (Set α)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : m = MeasurableSpace.generateFrom 𝒜)
    (h : ∀ s ∈ 𝒜, μ s ≤ ν s) : μ ≤ ν := by
  have : IsFiniteMeasure μ := ⟨(h _ h𝒜.univ_mem).trans_lt (measure_lt_top ν _)⟩
  have hd : (μ + ν).MeasureDense 𝒜 :=
    MeasureDense.of_generateFrom_isSetAlgebra_finite _ h𝒜 hgen
  refine Measure.le_iff.2 fun s hs ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨t, ht, hst⟩ := hd.approx s hs (measure_ne_top _ _) ε hε
  rw [add_apply, ENNReal.ofReal_coe_nnreal] at hst
  calc
    μ s ≤ μ t + μ (s ∆ t) := tsub_le_iff_left.mp le_measure_symmDiff
    _ ≤ (ν s + ν (t ∆ s)) + μ (s ∆ t) := by
      gcongr
      exact (h t ht).trans (tsub_le_iff_left.mp le_measure_symmDiff)
    _ ≤ ν s + ε := by
      rw [symmDiff_comm t s, add_assoc, add_comm (ν (s ∆ t))]
      exact add_le_add_right hst.le _

end MeasureTheory.Measure
