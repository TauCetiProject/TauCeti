/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Separable measures and the pseudometric space of finite-measure sets

A measure `μ` is separable (`MeasureTheory.IsSeparable μ`) when a countable family of measurable
sets approximates every measurable set of finite measure, in the measure of the symmetric
difference. This file identifies separability of `μ` with separability of the space of measurable
sets of finite measure with the pseudo-distance `μ(s ∆ t)`, the finite-measure part of Mathlib's
`MeasureTheory.MeasuredSets`. This is a pseudometric space, not a metric space: distinct sets that
agree almost everywhere are at distance zero. The statement here is about the pseudometric space
itself, not about its metric quotient, which identifies sets that are equal almost everywhere.

## Main results

* `TauCeti.mem_closure_iff_measure_symmDiff_lt`: closure in the finite-measure sets is
  approximation in the measure of the symmetric difference.
* `TauCeti.isSeparable_iff_separableSpace_measuredSets_measure_ne_top`: `μ` is separable exactly
  when the measurable sets of finite measure, with the pseudo-distance `μ(s ∆ t)`, form a
  separable space.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Definition 1.2.27.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- In the measurable sets of finite measure with the pseudo-distance `μ(s ∆ t)`, a set `s` lies
in the closure of a family `D` exactly when every `ε > 0` admits some `t ∈ D` with
`μ(s ∆ t) < ε`. -/
theorem mem_closure_iff_measure_symmDiff_lt {s : {s : MeasuredSets μ // μ s ≠ ∞}}
    {D : Set {s : MeasuredSets μ // μ s ≠ ∞}} :
    s ∈ closure D ↔ ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ D, μ (((s : MeasuredSets μ) : Set α) ∆ (t : MeasuredSets μ)) < ENNReal.ofReal ε := by
  simp only [EMetric.mem_closure_iff, Subtype.edist_eq, MeasuredSets.edist_def]
  refine ⟨fun h ε hε ↦ h _ (ENNReal.ofReal_pos.2 hε), fun h ε hε ↦ ?_⟩
  obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨t, htD, hst⟩ := h r (ENNReal.ofReal_pos.1 hr0)
  exact ⟨t, htD, hst.trans hrε⟩

/-- A measure `μ` is separable exactly when the measurable sets of finite measure, with the
pseudo-distance `μ(s ∆ t)` of `MeasureTheory.MeasuredSets`, form a separable space. -/
theorem isSeparable_iff_separableSpace_measuredSets_measure_ne_top :
    IsSeparable μ ↔ SeparableSpace {s : MeasuredSets μ // μ s ≠ ∞} := by
  constructor
  · intro _
    obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense μ
    refine ⟨{s | ((s : MeasuredSets μ) : Set α) ∈ 𝒜}, ?_, ?_⟩
    · exact h𝒜c.preimage (SetLike.coe_injective.comp Subtype.val_injective)
    · refine fun s ↦ mem_closure_iff_measure_symmDiff_lt.2 fun ε hε ↦ ?_
      obtain ⟨t, ht𝒜, hμt, hst⟩ := h𝒜.fin_meas_approx s.val.property s.property ε hε
      exact ⟨⟨⟨t, h𝒜.measurable t ht𝒜⟩, hμt⟩, ht𝒜, hst⟩
  · rintro ⟨D, hDc, hD⟩
    refine ⟨⟨(fun s : {s : MeasuredSets μ // μ s ≠ ∞} ↦ (s.val : Set α)) '' D, hDc.image _, ?_,
      ?_⟩⟩
    · rintro - ⟨s, -, rfl⟩
      exact s.val.property
    · intro s hs hμs ε hε
      obtain ⟨t, htD, hst⟩ := mem_closure_iff_measure_symmDiff_lt.1 (hD ⟨⟨s, hs⟩, hμs⟩) ε hε
      exact ⟨_, ⟨t, htD, rfl⟩, hst⟩

end TauCeti
