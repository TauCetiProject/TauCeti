/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Measure.Real

/-!
# Setwise limits of measures

This file constructs measures as setwise limits of families of measures.

Let the values `ν i s` converge along a nontrivial filter to a limit `m s`, for every measurable
set `s`. The set function `m` is finitely additive, but in general it is not a measure: the point
masses `δ_n` on `ℕ` have, along an ultrafilter that tends to infinity, a limit that vanishes on
finite sets and has total mass `1`. The limit is countably additive if the `ν i` are, in the limit,
uniformly absolutely continuous with respect to one finite measure `μ`: for every `ε > 0` there is
a `δ > 0` such that `μ s ≤ δ` implies that `ν i s ≤ ε` eventually.

In particular, a family of measures eventually dominated by a finite measure has a setwise
ultrafilter limit, which the same finite measure dominates. This is used to construct limits of the
finite-dimensional marginals of random fields.

Without absolute continuity, uniform convergence suffices: if the masses of a family of finite
measures converge uniformly on the measurable sets, along a nontrivial filter, then the limit is the
mass function of a finite measure. This is used to construct limits in total variation.

## Main statements

* `MeasureTheory.exists_measure_eq_of_tendsto`: setwise limits of uniformly absolutely continuous
  measures are measures;
* `MeasureTheory.Measure.exists_le_tendsto_apply_of_eventually_le`: setwise ultrafilter limits of
  dominated measures;
* `MeasureTheory.exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn`: uniform limits, on
  the measurable sets, of the masses of finite measures.

## Related formalization

B. Braams, [lean-MSSS at 6826ba2](https://github.com/bjbraams/lean-MSSS/blob/6826ba2/MSSS/Lattice/Gibbs/Existence.lean),
`MSSS.exists_measure_of_eventually_le`, is a statement reference for the dominated case.
-/

open Filter Set Function
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- **Setwise limits of uniformly absolutely continuous measures are measures.** Let the values of
measures `ν i` converge to `m s` along a nontrivial filter, for every measurable set `s`. Suppose
that for every `ε > 0` there is a `δ > 0` such that every measurable `s` with `μ s ≤ δ`, for a
finite measure `μ`, has `ν i s ≤ ε` eventually. Then `m` agrees on the measurable sets with a
measure. The masses `ν i univ` need not be bounded, and the limit may be infinite. -/
public theorem exists_measure_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ι → Measure α} {m : Set α → ℝ≥0∞}
    (hm : ∀ s, MeasurableSet s → Tendsto (fun i ↦ ν i s) l (𝓝 (m s)))
    {μ : Measure α} [IsFiniteMeasure μ]
    (hμ : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ s, MeasurableSet s → μ s ≤ δ → ∀ᶠ i in l, ν i s ≤ ε) :
    ∃ ρ : Measure α, ∀ s, MeasurableSet s → ρ s = m s := by
  have h0 : m ∅ = 0 := tendsto_nhds_unique (hm ∅ .empty) (by simp)
  refine ⟨Measure.ofMeasurable (fun s _ ↦ m s) h0 fun f hf hd ↦ ?_,
    fun s hs ↦ Measure.ofMeasurable_apply s hs⟩
  -- The remainder of the union after the first `n` sets.
  set r : ℕ → Set α := fun n ↦ ⋃ i ≥ n, f i
  have hr (n : ℕ) : MeasurableSet (r n) := .iUnion fun i ↦ .iUnion fun _ ↦ hf i
  -- Finite additivity passes to the limit.
  have hadd (n : ℕ) : m (⋃ i, f i) = ∑ i ∈ Finset.range n, m (f i) + m (r n) := by
    refine tendsto_nhds_unique (hm _ (.iUnion hf)) (((tendsto_finsetSum _ fun i _ ↦
      hm _ (hf i)).add (hm _ (hr n))).congr fun i ↦ ?_)
    have hdisj : Disjoint (⋃ j ∈ Finset.range n, f j) (r n) := by
      simp only [r, disjoint_iUnion_left, disjoint_iUnion_right, Finset.mem_range]
      exact fun k hk j hj ↦ hd (hj.trans_le hk).ne
    rw [← measure_biUnion_finset (fun _ _ _ _ hij ↦ hd hij) fun j _ ↦ hf j,
      ← measure_union hdisj (hr n)]
    congr 1
    ext x
    simp only [r, mem_union, mem_iUnion, Finset.mem_range, exists_prop, ← exists_or, ← or_and_right,
      lt_or_ge, true_and]
  -- The remainders have masses tending to `0` under `μ`, hence under `m`.
  have hμr := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := μ)
    (fun i ↦ (hf i).nullMeasurableSet) hd
  have hmr : Tendsto (fun n ↦ m (r n)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hμ ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hμr δ hδ] with n hn
    exact le_of_tendsto (hm _ (hr n)) (h _ (hr n) hn)
  refine tendsto_nhds_unique ((tendsto_const_nhds (f := atTop)).congr hadd) ?_
  simpa using CompleteLattice.summable.hasSum.tendsto_sum_nat.add hmr

namespace Measure

/-- Along an ultrafilter, a family of measures eventually bounded above by a finite measure
converges on every measurable set to a measure with the same upper bound. -/
public theorem exists_le_tendsto_apply_of_eventually_le {Ω κ : Type*} [MeasurableSpace Ω]
    (u : Ultrafilter κ) (μ : κ → Measure Ω) (ν : Measure Ω) [IsFiniteMeasure ν]
    (hμ : ∀ᶠ k in (u : Filter κ), μ k ≤ ν) :
    ∃ η : Measure Ω, η ≤ ν ∧ ∀ s, MeasurableSet s →
      Tendsto (fun k ↦ μ k s) (u : Filter κ) (𝓝 (η s)) := by
  have hlim (s : Set Ω) : ∃ a, Tendsto (fun k ↦ μ k s) (u : Filter κ) (𝓝 a) :=
    ⟨_, (u.map fun k ↦ μ k s).le_nhds_lim⟩
  choose p hp using hlim
  obtain ⟨η, hη⟩ := exists_measure_eq_of_tendsto (fun s _ ↦ hp s) (μ := ν) fun ε hε ↦
    ⟨ε, hε, fun s _ hs ↦ hμ.mono fun k hk ↦ (hk s).trans hs⟩
  refine ⟨η, Measure.le_iff.2 fun s hs ↦ ?_, fun s hs ↦ hη s hs ▸ hp s⟩
  exact hη s hs ▸ le_of_tendsto (hp s) (hμ.mono fun k hk ↦ hk s)

end Measure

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
