/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Setwise ultrafilter limits of dominated measures

A family of measures eventually dominated by a finite measure has a setwise ultrafilter limit.
The same finite measure dominates the limit and allows countable additivity to pass to the limit.
This is used to construct limits of the finite-dimensional marginals of random fields.

## Related formalization

B. Braams, [lean-MSSS at 6826ba2](https://github.com/bjbraams/lean-MSSS/blob/6826ba2/MSSS/Lattice/Gibbs/Existence.lean),
`MSSS.exists_measure_of_eventually_le`, is a statement reference. Here countable additivity
uses Mathlib's dominated convergence theorem for series.
-/

open Filter Set Function
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- Along an ultrafilter, a family of measures eventually bounded above by a finite measure
converges on every measurable set to a measure with the same upper bound. -/
public theorem exists_le_tendsto_apply_of_eventually_le {Ω κ : Type*} [MeasurableSpace Ω]
    (u : Ultrafilter κ) (μ : κ → Measure Ω) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hμ : ∀ᶠ k in (u : Filter κ), μ k ≤ ν) :
    ∃ η : Measure Ω, η ≤ ν ∧ ∀ s, MeasurableSet s →
      Tendsto (fun k ↦ μ k s) (u : Filter κ) (𝓝 (η s)) := by
  let p (s : Set Ω) : ℝ≥0∞ := (u.map fun k ↦ μ k s).lim
  have hp (s : Set Ω) : Tendsto (fun k ↦ μ k s) (u : Filter κ) (𝓝 (p s)) :=
    (u.map fun k ↦ μ k s).le_nhds_lim
  have hp_le (s : Set Ω) : p s ≤ ν s := le_of_tendsto (hp s) (hμ.mono fun k hk ↦ hk s)
  have hp_empty : p ∅ = 0 := tendsto_nhds_unique (hp ∅) (by simp)
  have hp_union {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n))
      (hd : Pairwise (Disjoint on s)) : p (⋃ n, s n) = ∑' n, p (s n) := by
    have hνsum : (∑' n, ν (s n)) ≠ ∞ := by
      rw [← measure_iUnion hd hs]
      exact measure_ne_top _ _
    have hsum : Summable (fun n ↦ ν.real (s n)) := ENNReal.summable_toReal hνsum
    have hlim (t : Set Ω) :
        Tendsto (fun k ↦ (μ k).real t) (u : Filter κ) (𝓝 (p t).toReal) :=
      (ENNReal.continuousAt_toReal
        (ne_top_of_le_ne_top (measure_ne_top ν t) (hp_le t))).tendsto.comp (hp t)
    have hdom : ∀ᶠ k in (u : Filter κ), ∀ n, ‖(μ k).real (s n)‖ ≤ ν.real (s n) := by
      filter_upwards [hμ] with k hk n
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hk _)
    have hsumlim := tendsto_tsum_of_dominated_convergence hsum (fun n ↦ hlim (s n)) hdom
    have hreal : (p (⋃ n, s n)).toReal = ∑' n, (p (s n)).toReal :=
      tendsto_nhds_unique (hlim _) (hsumlim.congr' (hμ.mono fun k hk ↦ by
        simp only [measureReal_def]
        rw [measure_iUnion hd hs, ENNReal.tsum_toReal_eq]
        exact fun n ↦ ne_top_of_le_ne_top (measure_ne_top ν _) (hk _)))
    have hp_sum : (∑' n, p (s n)) ≠ ∞ :=
      ne_top_of_le_ne_top hνsum (tsum_le_tsum fun n ↦ hp_le (s n))
    exact (ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top (measure_ne_top ν _) (hp_le _)) hp_sum).mp
      (hreal.trans (ENNReal.tsum_toReal_eq fun n ↦
        ne_top_of_le_ne_top (measure_ne_top ν _) (hp_le _)).symm)
  let η := Measure.ofMeasurable (fun s _ ↦ p s) hp_empty (fun _ hs hd ↦ hp_union hs hd)
  refine ⟨η, Measure.le_iff.2 fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [Measure.ofMeasurable_apply s hs]
    exact hp_le s
  · rw [Measure.ofMeasurable_apply s hs]
    exact hp s

end MeasureTheory.Measure
