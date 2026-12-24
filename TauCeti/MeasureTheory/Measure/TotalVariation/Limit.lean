/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Limits in total variation

The finite measures on a measurable space are complete for the total variation distance: a
sequence `μ n` of finite measures whose distances `tvDist (μ m) (μ n)` are bounded, for `m ≤ n`,
by a sequence `b m` tending to `0` converges in total variation to a finite measure `ν`, with
`tvDist (μ m) ν ≤ b m`. The limit is built setwise: on each measurable set the masses
`(μ n).real s` form a Cauchy sequence, they converge uniformly in `s`, and the uniform
convergence lets countable additivity pass to the limit.

The main consequence is that a sequence of finite measures whose consecutive distances
`tvDist (μ n) (μ (n + 1))` are summable converges in total variation, with distance to the limit
at most the tail of that series; the limit of probability measures is a probability measure, and
a limit in total variation is unique. This is how the stationary laws of a time-inhomogeneous
Markov chain with summable variation acquire a limiting law (the Isaacson–Madsen theorem on
strong ergodicity).

## Main statements

* `MeasureTheory.tvDist_le_Ico_sum_tvDist`: the polygon inequality for total variation;
* `MeasureTheory.exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn`: a uniform limit, on
  the measurable sets, of the masses of finite measures is the mass function of a finite measure;
* `MeasureTheory.exists_isFiniteMeasure_forall_tvDist_le`: completeness of the finite measures for
  the total variation distance, with an explicit rate;
* `MeasureTheory.exists_isFiniteMeasure_forall_tvDist_le_tsum`: summable consecutive distances give
  a limit within the tail of the series;
* `MeasureTheory.exists_isProbabilityMeasure_tendsto_tvDist_of_summable`: the same for probability
  measures, with a probability limit;
* `MeasureTheory.isProbabilityMeasure_of_tendsto_tvDist`,
  `MeasureTheory.eq_of_tendsto_tvDist`: a finite limit in total variation of probability measures
  is a probability measure, and limits in total variation are unique.

## References

* D. L. Isaacson and R. W. Madsen, *Markov Chains: Theory and Applications*, Wiley, 1976.
* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Adv. in Appl. Probab. 18 (1986), 747–771, proof of Theorem 4.2.
-/

public section

open Filter Function Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The polygon inequality for the total variation distance: the distance between two terms of
a sequence of finite measures is at most the sum of the consecutive distances between them. -/
theorem tvDist_le_Ico_sum_tvDist (μ : ℕ → Measure α) [∀ n, IsFiniteMeasure (μ n)] {m n : ℕ}
    (h : m ≤ n) :
    tvDist (μ m) (μ n) ≤ ∑ i ∈ Finset.Ico m n, tvDist (μ i) (μ (i + 1)) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    exact (tvDist_triangle _ (μ n) _).trans (by gcongr)

/-- A finite limit in total variation of probability measures, along a nontrivial filter, is a
probability measure. -/
theorem isProbabilityMeasure_of_tendsto_tvDist {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure α} [IsFiniteMeasure ν]
    (h : Tendsto (fun i ↦ tvDist (μ i) ν) l (𝓝 0)) : IsProbabilityMeasure ν := by
  have h0 : |1 - ν.real univ| ≤ 0 := ge_of_tendsto' h fun i ↦ by
    simpa using abs_measureReal_sub_le_tvDist (μ := μ i) (ν := ν) MeasurableSet.univ
  rw [isProbabilityMeasure_iff_real]
  linarith [abs_nonpos_iff.1 h0]

/-- Limits in total variation are unique: two finite measures that are both limits, along a
nontrivial filter, of the same family of finite measures are equal. -/
theorem eq_of_tendsto_tvDist {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → Measure α}
    [∀ i, IsFiniteMeasure (μ i)] {ν ν' : Measure α} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : Tendsto (fun i ↦ tvDist (μ i) ν) l (𝓝 0))
    (h' : Tendsto (fun i ↦ tvDist (μ i) ν') l (𝓝 0)) : ν = ν' := by
  have hle : tvDist ν ν' ≤ 0 := by
    refine ge_of_tendsto' (by simpa using h.add h') fun i ↦ ?_
    rw [tvDist_comm (μ i) ν]
    exact tvDist_triangle _ _ _
  exact (tvDist_eq_zero_iff).1 (le_antisymm hle tvDist_nonneg)

/-- Countable additivity passes to a uniform limit, on the measurable sets, of the masses of
finite measures. -/
private theorem hasSum_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] {f : Set α → ℝ}
    (h : TendstoUniformlyOn (fun i s ↦ (μ i).real s) f l {s | MeasurableSet s})
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) :
    HasSum (fun n ↦ f (A n)) (f (⋃ n, A n)) := by
  set C : ℕ → Set α := fun N ↦ ⋃ n ∈ Finset.range N, A n
  have hC (N : ℕ) : MeasurableSet (C N) := Finset.measurableSet_biUnion _ fun n _ ↦ hA n
  have hCU : ⋃ N, C N = ⋃ n, A n := by
    ext x
    simp only [C, mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, n, _, hx⟩ ↦ ⟨n, hx⟩, fun ⟨n, hx⟩ ↦ ⟨n + 1, n, n.lt_succ_self, hx⟩⟩
  -- Finite additivity: the partial sums are the values of `f` on the partial unions.
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, f (A n) = f (C N) := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun n _ ↦ h.tendsto_at (hA n)) ?_
    have hμsum (i : ι) : (μ i).real (C N) = ∑ n ∈ Finset.range N, (μ i).real (A n) :=
      measureReal_biUnion_finset (hd.set_pairwise _) fun n _ ↦ hA n
    simpa only [hμsum] using h.tendsto_at (hC N)
  have hf_nonneg (n : ℕ) : 0 ≤ f (A n) :=
    ge_of_tendsto' (h.tendsto_at (hA n)) fun _ ↦ measureReal_nonneg
  rw [hasSum_iff_tendsto_nat_of_nonneg hf_nonneg, funext hsum, Metric.tendsto_atTop]
  intro ε hε
  -- Compare with one measure `μ i` that is uniformly `ε / 3`-close to `f`, and use its
  -- continuity from below.
  obtain ⟨i, hi⟩ :=
    (Metric.tendstoUniformlyOn_iff.1 h (ε / 3) (div_pos hε three_pos)).exists
  have hμC : Tendsto (fun N ↦ (μ i).real (C N)) atTop (𝓝 ((μ i).real (⋃ n, A n))) := by
    rw [← hCU]
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop fun N N' hNN' ↦ biUnion_subset_biUnion_left fun n hn ↦ ?_)
    simp only [Finset.coe_range, mem_Iio] at hn ⊢
    omega
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hμC (ε / 3) (div_pos hε three_pos)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 := hi (C N) (hC N)
  have h2 := hi (⋃ n, A n) (MeasurableSet.iUnion hA)
  have h3 := hN₀ N hN
  rw [Real.dist_eq, abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- A set function that is the uniform limit, on the measurable sets, of the masses of finite
measures along a nontrivial filter is the mass function of a finite measure. -/
theorem exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    [l.NeBot] {μ : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] {f : Set α → ℝ}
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

/-- The finite measures are complete for the total variation distance. If the distances between
the terms of a sequence of finite measures are bounded by `tvDist (μ m) (μ n) ≤ b m` for
`m ≤ n`, where `b m → 0`, then there is a finite measure `ν` with `tvDist (μ m) ν ≤ b m` for
every `m`. -/
theorem exists_isFiniteMeasure_forall_tvDist_le {μ : ℕ → Measure α} [∀ n, IsFiniteMeasure (μ n)]
    {b : ℕ → ℝ} (hμ : ∀ m n, m ≤ n → tvDist (μ m) (μ n) ≤ b m) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧ ∀ m, tvDist (μ m) ν ≤ b m := by
  -- On each measurable set the masses form a Cauchy sequence; `f` collects their limits.
  set f : Set α → ℝ := fun s ↦ limUnder atTop fun n ↦ (μ n).real s
  have hf {s : Set α} (hs : MeasurableSet s) :
      Tendsto (fun n ↦ (μ n).real s) atTop (𝓝 (f s)) :=
    (cauchySeq_of_le_tendsto_0' b (fun m n hmn ↦ by
      rw [Real.dist_eq]
      exact (abs_measureReal_sub_le_tvDist hs).trans (hμ m n hmn)) hb).tendsto_limUnder
  -- The convergence is uniform in the set, at rate `b`, so `f` is the mass function of a
  -- finite measure `ν`.
  have hf_le {s : Set α} (hs : MeasurableSet s) (m : ℕ) : |(μ m).real s - f s| ≤ b m := by
    refine le_of_tendsto ((tendsto_const_nhds.sub (hf hs)).abs) ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (abs_measureReal_sub_le_tvDist hs).trans (hμ m n hn)
  obtain ⟨ν, hν, hνf⟩ := exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ (hb.eventually (gt_mem_nhds hε)).mono
      fun m hm s hs ↦ by
        rw [dist_comm, Real.dist_eq]
        exact (hf_le hs m).trans_lt hm) (l := atTop)
  refine ⟨ν, hν, fun m ↦ ENNReal.toReal_le_of_le_ofReal (tvDist_nonneg.trans (hμ m m le_rfl)) ?_⟩
  -- Every partition sum in the formula of `etvDist` passes to the limit.
  rw [etvDist_eq_iSup_finPartition_eNorm]
  refine iSup_le fun P ↦ ?_
  have hP : ∑ p ∈ P.parts, |(μ m).real p - ν.real p| ≤ b m := by
    refine le_of_tendsto (tendsto_finsetSum _ fun p _ ↦
      (tendsto_const_nhds.sub ((hνf _ p.property).symm ▸ hf p.property)).abs) ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (sum_abs_measureReal_sub_le_tvDist P).trans (hμ m n hn)
  calc ∑ p ∈ P.parts, ‖(μ m).real p - ν.real p‖ₑ
      = ENNReal.ofReal (∑ p ∈ P.parts, |(μ m).real p - ν.real p|) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        simp only [Real.eNorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal (b m) := ENNReal.ofReal_le_ofReal hP

/-- A sequence of finite measures whose consecutive total variation distances are summable
converges in total variation to a finite measure `ν`, and the distance from `μ n` to `ν` is at
most the tail `∑' i, tvDist (μ (i + n)) (μ (i + n + 1))` of that series. -/
theorem exists_isFiniteMeasure_forall_tvDist_le_tsum {μ : ℕ → Measure α}
    [∀ n, IsFiniteMeasure (μ n)] (h : Summable fun n ↦ tvDist (μ n) (μ (n + 1))) :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧
      ∀ n, tvDist (μ n) ν ≤ ∑' i, tvDist (μ (i + n)) (μ (i + n + 1)) := by
  refine exists_isFiniteMeasure_forall_tvDist_le (fun m n hmn ↦ ?_)
    (tendsto_sum_nat_add fun i ↦ tvDist (μ i) (μ (i + 1)))
  refine (tvDist_le_Ico_sum_tvDist μ hmn).trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [add_comm m]
  exact ((summable_nat_add_iff m).2 h).sum_le_tsum _ fun _ _ ↦ tvDist_nonneg

/-- A sequence of probability measures whose consecutive total variation distances are summable
converges in total variation to a probability measure. -/
theorem exists_isProbabilityMeasure_tendsto_tvDist_of_summable {μ : ℕ → Measure α}
    [∀ n, IsProbabilityMeasure (μ n)] (h : Summable fun n ↦ tvDist (μ n) (μ (n + 1))) :
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0) := by
  obtain ⟨ν, hν, hle⟩ := exists_isFiniteMeasure_forall_tvDist_le_tsum h
  have hlim : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tvDist_nonneg) hle
      (tendsto_sum_nat_add fun i ↦ tvDist (μ i) (μ (i + 1)))
  exact ⟨ν, isProbabilityMeasure_of_tendsto_tvDist hlim, hlim⟩

end MeasureTheory
