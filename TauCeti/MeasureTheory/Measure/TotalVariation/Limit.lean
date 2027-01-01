/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.MeasureTheory.Measure.SetwiseLimit
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Limits in total variation

The finite measures on a measurable space are complete for the total variation distance: a
family `μ i` of finite measures, indexed by a nonempty join-semilattice, whose distances
`tvDist (μ i) (μ j)` are bounded, for `i ≤ j`, by a quantity `b i` tending to `0` converges in
total variation to a finite measure `ν`, with `tvDist (μ i) ν ≤ b i`. The limit is built setwise:
on each measurable set the masses `(μ i).real s` are Cauchy, they converge uniformly in `s`, and
a uniform limit of the masses of finite measures is the mass function of a finite measure
(`MeasureTheory.exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn`).

The main consequence is that a sequence of finite measures whose consecutive distances
`tvDist (μ n) (μ (n + 1))` are summable converges in total variation, with distance to the limit
at most the tail of that series; the limit of probability measures is a probability measure, and
a limit in total variation is unique. This is how the stationary laws of a time-inhomogeneous
Markov chain with summable variation acquire a limiting law (the Isaacson–Madsen theorem on
strong ergodicity).

## Main statements

* `MeasureTheory.tvDist_le_Ico_sum_tvDist`: the polygon inequality for total variation;
* `MeasureTheory.exists_isFiniteMeasure_forall_tvDist_le`: completeness of the finite measures for
  the total variation distance, with an explicit rate;
* `MeasureTheory.exists_isFiniteMeasure_forall_tvDist_le_tsum`: summable consecutive distances give
  a limit within the tail of the series;
* `MeasureTheory.exists_isProbabilityMeasure_tendsto_tvDist_of_summable`: the same for probability
  measures, with a probability limit;
* `MeasureTheory.isProbabilityMeasure_of_tendsto_tvDist`,
  `MeasureTheory.eq_of_tendsto_tvDist`: a finite limit in total variation of probability measures
  is a probability measure, and limits in total variation are unique.
* `MeasureTheory.exists_isProbabilityMeasure_forall_abs_measureReal_sub_le`: an indexed family
  of probabilities with uniform measurable-set Cauchy bound `ε i → 0` has a probability limit with
  the same bound at every index.

## References

* D. L. Isaacson and R. W. Madsen, *Markov Chains: Theory and Applications*, Wiley, 1976.
* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Adv. in Appl. Probab. 18 (1986), 747–771, proof of Theorem 4.2.
-/

public section

open Filter Set Topology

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

/-- The finite measures are complete for the total variation distance. If the distances between
the members of a family of finite measures, indexed by a nonempty join-semilattice, are bounded by
`tvDist (μ i) (μ j) ≤ b i` for `i ≤ j`, where `b i → 0`, then there is a finite measure `ν` with
`tvDist (μ i) ν ≤ b i` for every `i`. -/
theorem exists_isFiniteMeasure_forall_tvDist_le {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {μ : ι → Measure α} [∀ i, IsFiniteMeasure (μ i)] {b : ι → ℝ}
    (hμ : ∀ i j, i ≤ j → tvDist (μ i) (μ j) ≤ b i) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ ν : Measure α, IsFiniteMeasure ν ∧ ∀ i, tvDist (μ i) ν ≤ b i := by
  -- On each measurable set the masses are Cauchy; `f` collects their limits.
  set f : Set α → ℝ := fun s ↦ limUnder atTop fun i ↦ (μ i).real s
  have hf {s : Set α} (hs : MeasurableSet s) :
      Tendsto (fun i ↦ (μ i).real s) atTop (𝓝 (f s)) :=
    (cauchySeq_of_le_tendsto_0' b (fun i j hij ↦ by
      rw [Real.dist_eq]
      exact (abs_measureReal_sub_le_tvDist hs).trans (hμ i j hij)) hb).tendsto_limUnder
  -- The convergence is uniform in the set, at rate `b`, so `f` is the mass function of a
  -- finite measure `ν`.
  have hf_le {s : Set α} (hs : MeasurableSet s) (i : ι) : |(μ i).real s - f s| ≤ b i := by
    refine le_of_tendsto ((tendsto_const_nhds.sub (hf hs)).abs) ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (abs_measureReal_sub_le_tvDist hs).trans (hμ i j hj)
  obtain ⟨ν, hν, hνf⟩ := exists_isFiniteMeasure_measureReal_eq_of_tendstoUniformlyOn
    (TauCeti.tendstoUniformlyOn_of_dist_le hb (.of_forall fun i s hs ↦ by
      rw [Real.dist_eq]
      exact hf_le hs i))
  -- Every partition sum in the formula for `tvDist` passes to the limit.
  refine ⟨ν, hν, fun i ↦ ?_⟩
  rw [tvDist_eq_iSup_finPartition_abs]
  refine Real.iSup_le (fun P ↦ ?_) (tvDist_nonneg.trans (hμ i i le_rfl))
  refine le_of_tendsto (tendsto_finsetSum _ fun p _ ↦
    (tendsto_const_nhds.sub ((hνf _ p.property).symm ▸ hf p.property)).abs) ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (sum_abs_measureReal_sub_le_tvDist P).trans (hμ i j hj)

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

section
variable {E : Type*} [MeasurableSpace E]

/-- If probabilities indexed by a nonempty join-semilattice satisfy a uniform measurable-set
Cauchy bound `ε i` tending to zero along `atTop`, there is a probability limit with the same bound
`ε i` on measurable sets at every index `i`. -/
theorem exists_isProbabilityMeasure_forall_abs_measureReal_sub_le {ι : Type*}
    [Nonempty ι] [SemilatticeSup ι] {μ : ι → Measure E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) {ε : ι → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n m, n ≤ m → ∀ A, MeasurableSet A → |(μ n).real A - (μ m).real A| ≤ ε n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧
      ∀ n, ∀ A, MeasurableSet A → |(μ n).real A - π.real A| ≤ ε n := by
  have : ∀ n, IsProbabilityMeasure (μ n) := hμ
  have hb : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
    simpa using hε.const_mul 2
  obtain ⟨π, hπ, hle⟩ := exists_isFiniteMeasure_forall_tvDist_le (μ := μ)
    (b := fun n ↦ 2 * ε n)
    (fun n m hnm ↦ (tvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ by
      linarith [(abs_le.1 (hc n m hnm A hA)).2]) hb
  have htend : Tendsto (fun n ↦ tvDist (μ n) π) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tvDist_nonneg) hle hb
  have := isProbabilityMeasure_of_tendsto_tvDist htend
  refine ⟨π, this, fun n A _ ↦ ?_⟩
  have := abs_measureReal_sub_le_tvDist_div_two (μ := μ n) (ν := π) (by simp) A
  linarith [hle n]

end

end MeasureTheory
