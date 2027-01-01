/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Setwise limits of measures

This file constructs measures as setwise limits of families of measures.

A family of measures eventually dominated by a finite measure has a setwise ultrafilter limit.
The same finite measure dominates the limit and allows countable additivity to pass to the limit.
This is used to construct limits of the finite-dimensional marginals of random fields.

Without domination, uniform convergence suffices: if the masses of a family of finite measures
converge uniformly on the measurable sets, along a nontrivial filter, then the limit is the mass
function of a finite measure. This is used to construct limits in total variation.

## Main statements

* `MeasureTheory.Measure.exists_le_tendsto_apply_of_eventually_le`: setwise ultrafilter limits of
  dominated measures;
* `MeasureTheory.exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn`: uniform limits, on
  the measurable sets, of the masses of finite measures.
* `MeasureTheory.tendsto_measure_of_tendsto_measureReal`: For finite measures, convergence along a
  filter of the real-valued masses `(μ i).real A` to `π.real A` implies convergence of the
  `ℝ≥0∞`-valued masses `μ i A` to `π A`.

## Related formalization

B. Braams, [lean-MSSS at 6826ba2](https://github.com/bjbraams/lean-MSSS/blob/6826ba2/MSSS/Lattice/Gibbs/Existence.lean),
`MSSS.exists_measure_of_eventually_le`, is a statement reference for the dominated case. Here
countable additivity in that case uses Mathlib's dominated convergence theorem for series.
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
  have hp (s : Set Ω) : Tendsto (fun k ↦ μ k s) (u : Filter κ) (𝓝 (p s)) := by
    rw [Filter.Tendsto, ← Ultrafilter.coe_map]
    exact (u.map fun k ↦ μ k s).le_nhds_lim
  have hp_le (s : Set Ω) : p s ≤ ν s := le_of_tendsto (hp s) (hμ.mono fun k hk ↦ hk s)
  have hp_ne_top (s : Set Ω) : p s ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top ν s) (hp_le s)
  have hp_empty : p ∅ = 0 := tendsto_nhds_unique (hp ∅) (by simp)
  have hp_union {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n))
      (hd : Pairwise (Disjoint on s)) : p (⋃ n, s n) = ∑' n, p (s n) := by
    have hνsum : (∑' n, ν (s n)) ≠ ∞ := by
      rw [← measure_iUnion hd hs]
      exact measure_ne_top _ _
    have hsum : Summable (fun n ↦ ν.real (s n)) := summable_measure_toReal hs hd
    have hlim (t : Set Ω) :
        Tendsto (fun k ↦ (μ k).real t) (u : Filter κ) (𝓝 (p t).toReal) :=
      (ENNReal.continuousAt_toReal (hp_ne_top t)).tendsto.comp (hp t)
    have hdom : ∀ᶠ k in (u : Filter κ), ∀ n, ‖(μ k).real (s n)‖ ≤ ν.real (s n) := by
      filter_upwards [hμ] with k hk n
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hk _)
    have hsumlim := tendsto_tsum_of_dominated_convergence hsum (fun n ↦ hlim (s n)) hdom
    have hreal : (p (⋃ n, s n)).toReal = ∑' n, (p (s n)).toReal :=
      tendsto_nhds_unique (hlim _) (hsumlim.congr' (hμ.mono fun k hk ↦
        (measureReal_iUnion hd hs fun n ↦ ne_top_of_le_ne_top (measure_ne_top ν _) (hk _)).symm))
    have hp_sum : (∑' n, p (s n)) ≠ ∞ :=
      ne_top_of_le_ne_top hνsum (tsum_le_tsum fun n ↦ hp_le (s n))
    exact (ENNReal.toReal_eq_toReal_iff' (hp_ne_top _) hp_sum).mp
      (hreal.trans (ENNReal.tsum_toReal_eq fun n ↦ hp_ne_top (s n)).symm)
  let η := Measure.ofMeasurable (fun s _ ↦ p s) hp_empty (fun _ hs hd ↦ hp_union hs hd)
  refine ⟨η, Measure.le_iff.2 fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [Measure.ofMeasurable_apply s hs]
    exact hp_le s
  · rw [Measure.ofMeasurable_apply s hs]
    exact hp s

end MeasureTheory.Measure

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Countable additivity passes to a uniform limit, on the measurable sets, of the masses of
finite measures. -/
private theorem hasSum_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] {f : Set α → ℝ}
    (h : TendstoUniformlyOn (fun i s ↦ (μ i).real s) f l {s | MeasurableSet s})
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) :
    HasSum (fun n ↦ f (A n)) (f (⋃ n, A n)) := by
  set C : ℕ → Set α := fun N ↦ ⋃ n ∈ Finset.range N, A n
  have hC (N : ℕ) : MeasurableSet (C N) := Finset.measurableSet_biUnion _ fun n _ ↦ hA n
  have hμsum (i : ι) (N : ℕ) : ∑ n ∈ Finset.range N, (μ i).real (A n) = (μ i).real (C N) :=
    (measureReal_biUnion_finset (hd.set_pairwise _) fun n _ ↦ hA n).symm
  -- Finite additivity: the partial sums are the values of `f` on the partial unions.
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, f (A n) = f (C N) := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun n _ ↦ h.tendsto_at (hA n)) ?_
    simpa only [hμsum] using h.tendsto_at (hC N)
  -- Each `μ i` is countably additive.
  have hμC (i : ι) : Tendsto (fun N ↦ (μ i).real (C N)) atTop (𝓝 ((μ i).real (⋃ n, A n))) := by
    have hμA : HasSum (fun n ↦ (μ i).real (A n)) ((μ i).real (⋃ n, A n)) := by
      rw [measureReal_iUnion hd hA]
      exact (summable_measure_toReal hA hd).hasSum
    simpa only [hμsum] using hμA.tendsto_sum_nat
  -- The convergence is uniform on the partial unions, so the two limits can be interchanged.
  have hu : TendstoUniformly (fun i N ↦ (μ i).real (C N)) (fun N ↦ f (C N)) l :=
    fun u hu ↦ (h u hu).mono fun _ hi N ↦ hi _ (hC N)
  rw [hasSum_iff_tendsto_nat_of_nonneg
    fun n ↦ ge_of_tendsto' (h.tendsto_at (hA n)) fun _ ↦ measureReal_nonneg, funext hsum]
  exact hu.tendsto_of_eventually_tendsto (.of_forall hμC) (h.tendsto_at (.iUnion hA))

/-- A set function that is the uniform limit, on the measurable sets, of the masses of finite
measures along a nontrivial filter is the mass function of a finite measure. -/
public theorem exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn {ι : Type*}
    {l : Filter ι} [l.NeBot] {μ : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] {f : Set α → ℝ}
    (h : TendstoUniformlyOn (fun i s ↦ (μ i).real s) f l {s | MeasurableSet s}) :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧ ∀ s, MeasurableSet s → ν.real s = f s := by
  have hf_nonneg {s : Set α} (hs : MeasurableSet s) : 0 ≤ f s :=
    ge_of_tendsto' (h.tendsto_at hs) fun _ ↦ measureReal_nonneg
  let ν : Measure α := Measure.ofMeasurable (fun s _ ↦ ENNReal.ofReal (f s))
    (by
      have : f ∅ = 0 := tendsto_nhds_unique (h.tendsto_at MeasurableSet.empty) (by simp)
      simp [this])
    (fun A hA hd ↦ by
      rw [← (hasSum_of_tendstoUniformlyOn h hA hd).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ hf_nonneg (hA n)) (hasSum_of_tendstoUniformlyOn h hA hd).summable])
  refine ⟨ν, ⟨by simp [ν, Measure.ofMeasurable_apply univ MeasurableSet.univ]⟩, fun s hs ↦ ?_⟩
  rw [measureReal_def, Measure.ofMeasurable_apply s hs, ENNReal.toReal_ofReal (hf_nonneg hs)]

end MeasureTheory

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E]

/-- For finite measures, convergence along a filter of the real-valued masses `(μ i).real A` to
`π.real A` implies convergence of the `ℝ≥0∞`-valued masses `μ i A` to `π A`. -/
theorem tendsto_measure_of_tendsto_measureReal {ι : Type*} {l : Filter ι}
    {μ : ι → Measure E} {π : Measure E}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure π] {A : Set E}
    (h : Tendsto (fun i ↦ (μ i).real A) l (𝓝 (π.real A))) :
    Tendsto (fun i ↦ μ i A) l (𝓝 (π A)) :=
  (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 h

end MeasureTheory

end

end
