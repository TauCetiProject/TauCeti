/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Algebra.Order.Floor.Semiring
import TauCeti.Topology.Order.Monotone.UniformConvergence

/-!
# Convergence in probability of monotone processes

Let `V i t`, for `t` in a compact linear order, be real random variables on measure spaces that may
vary with `i`, such that `t ↦ V i t ω` is monotone for every `ω`. If `V i t` converges in
probability to `g t` for every `t`, and `g` is continuous, then the convergence is uniform in `t`:
the measure of the event that `|V i t - g t| ≥ ε` for some `t` tends to `0`
(`TauCeti.tendsto_measure_exists_le_abs_sub_of_monotone`). As a consequence, the increments of `V i`
between two random times whose distance is at most a constant `δ i → 0` tend to `0` in probability
(`TauCeti.tendstoInProbability_dist_of_monotone`). No measurability is assumed, the measure of a
set being its outer measure.

The case of interest is that of the partial sums `∑_{j < ⌊c i t⌋} Y i j` of arrays of nonnegative
random variables, run at speeds `c i`. If they converge in probability to `g t` for every `t ≥ 0`,
with `g` continuous, then the largest term up to time `T` tends to `0` in probability
(`TauCeti.tendsto_measure_exists_lt_floor_le_of_tendsto_sum`): a term is the jump of the partial
sums at some time. For the squares of the entries of a real array, this says that the row maxima
`max_{j < ⌊c i T⌋} |X i j|` tend to `0` in probability
(`TauCeti.tendstoInProbability_sup_nnnorm_of_tendsto_sum_sq`).

## References

* G. Pólya, *Über den zentralen Grenzwertsatz der Wahrscheinlichkeitsrechnung und das
  Momentenproblem*, Math. Z. 8 (1920), 171–181.
* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340, pp. 337–338, where the
  increments of the sums of squares of a martingale difference array are treated in this way.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped NNReal

namespace TauCeti

variable {ι : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- **Pólya's theorem in probability.** If the processes `V i`, indexed by a compact linear order,
have monotone paths and converge in probability at every time to a continuous function `g`, they
converge to `g` in probability uniformly in time. -/
theorem tendsto_measure_exists_le_abs_sub_of_monotone {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [CompactSpace α] {V : ∀ i, α → Ω i → ℝ} {g : α → ℝ}
    (hV : ∀ i ω, Monotone fun t ↦ V i t ω) (hg : Continuous g)
    (h : ∀ t, TendstoInProbability μ (fun i ↦ V i t) l (g t)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i {ω | ∃ t, ε ≤ |V i t ω - g t|}) l (𝓝 0) := by
  obtain ⟨s, hs⟩ := hg.exists_finset_forall_monotone_abs_sub_le (ε := ε / 3) (by positivity)
  refine tendsto_measure_of_subset_biUnion_finset s
    (fun t _ ↦ tendstoInProbability_iff_dist.1 (h t) (ε / 3) (by positivity))
    (.of_forall fun i ω ⟨t, ht⟩ ↦ ?_)
  by_contra hω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and, not_le,
    Real.dist_eq] at hω
  linarith [hs (V i · ω) (ε / 3) (hV i ω) (fun t ht ↦ (hω t ht).le) t]

/-- If the processes `V i`, indexed by a compact linear order, have monotone paths and converge in
probability at every time to a continuous function, then their increments between two random times
at distance at most a constant `δ i → 0` tend to `0` in probability. -/
theorem tendstoInProbability_dist_of_monotone {α : Type*} [LinearOrder α] [PseudoMetricSpace α]
    [OrderTopology α] [CompactSpace α] {V : ∀ i, α → Ω i → ℝ} {g : α → ℝ}
    (hV : ∀ i ω, Monotone fun t ↦ V i t ω) (hg : Continuous g)
    (h : ∀ t, TendstoInProbability μ (fun i ↦ V i t) l (g t)) {σ τ : ∀ i, Ω i → α} {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (hστ : ∀ i ω, dist (σ i ω) (τ i ω) ≤ δ i) :
    TendstoInProbability μ (fun i ω ↦ dist (V i (σ i ω) ω) (V i (τ i ω) ω)) l 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) (ε / 4) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_exists_le_abs_sub_of_monotone hV hg h (ε := ε / 4) (by positivity))
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδ.eventually_lt_const hη] with i hi
  refine measure_mono fun ω hω ↦ ?_
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hnot
  have h₁ := abs_lt.1 (hnot (σ i ω))
  have h₂ := abs_lt.1 (hnot (τ i ω))
  have h₃ := abs_lt.1 (hgη ((hστ i ω).trans_lt hi))
  rw [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs, abs_dist, Real.dist_eq] at hω
  exact hω.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)

/-! ### Partial sums of nonnegative arrays -/

section Array

variable {c : ι → ℝ≥0} {g : ℝ≥0 → ℝ}

/-- If the partial sums `∑_{j < ⌊c i t⌋} Y i j` of arrays of nonnegative random variables converge
in probability to `g t` for every `t`, with `g` continuous, then their terms up to time `T` are
uniformly small in probability. -/
theorem tendsto_measure_exists_lt_floor_le_of_tendsto_sum {Y : ∀ i, ℕ → Ω i → ℝ}
    (hY : ∀ i j ω, 0 ≤ Y i j ω)
    (h : ∀ t : ℝ≥0,
      TendstoInProbability μ (fun i ω ↦ ∑ j ∈ range ⌊c i * t⌋₊, Y i j ω) l (g t))
    (hg : Continuous g) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i {ω | ∃ j < ⌊c i * T⌋₊, ε ≤ Y i j ω}) l (𝓝 0) := by
  have hmono (i : ι) (ω : Ω i) : Monotone fun t : Set.Icc 0 T ↦ ∑ j ∈ range ⌊c i * t⌋₊, Y i j ω :=
    fun s t hst ↦ sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.monotone_floor_const_mul zero_le (Subtype.coe_le_coe.2 hst)))
      fun j _ _ ↦ hY i j ω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_le_abs_sub_of_monotone hmono (hg.comp continuous_subtypeVal)
      (fun t ↦ h t) (ε := ε / 4) (by positivity)) (fun _ ↦ zero_le)
    fun i ↦ measure_mono fun ω ⟨j, hj, hεj⟩ ↦ ?_
  by_contra hnot
  simp only [Set.mem_ofPred_eq, Subtype.exists, not_exists, not_le, Function.comp_apply] at hnot
  have hc : 0 < c i := pos_iff_ne_zero.2 fun h ↦ by simp [h] at hj
  -- The term `j` is the jump of the partial sums at the time `t = (j + 1) / c i`.
  set t : ℝ≥0 := (j + 1 : ℕ) / c i
  have hct : ⌊c i * t⌋₊ = j + 1 := by rw [mul_div_cancel₀ _ hc.ne', Nat.floor_natCast]
  have htT : t ≤ T := (div_le_iff₀' hc).2 ((Nat.le_floor_iff zero_le).1 hj)
  have hlt : (j / c i : ℝ≥0) < t := div_lt_div_of_pos_right (by exact_mod_cast j.lt_succ_self) hc
  have := nhdsLT_neBot_of_exists_lt ⟨_, hlt⟩
  -- Compare it with a time `s < t` near `t`, before which there are only `j` terms.
  obtain ⟨s, hs, hsj, hst⟩ := (((hg.tendsto t).eventually
    (Metric.ball_mem_nhds (g t) (by positivity : 0 < ε / 4))).filter_mono nhdsWithin_le_nhds |>.and
      (Ico_mem_nhdsLT hlt)).exists
  have hcs : ⌊c i * s⌋₊ = j := by
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨(div_le_iff₀' hc).1 hsj, by exact_mod_cast (lt_div_iff₀' hc).1 hst⟩
  have h₁ := abs_lt.1 (hnot t ⟨zero_le, htT⟩)
  have h₂ := abs_lt.1 (hnot s ⟨zero_le, hst.le.trans htT⟩)
  have h₃ := abs_lt.1 (Metric.mem_ball.1 hs)
  rw [hct, sum_range_succ] at h₁
  rw [hcs] at h₂
  linarith

/-- If the sums of squares `∑_{j < ⌊c i t⌋} (X i j) ^ 2` of real arrays converge in probability to
`g t` for every `t`, with `g` continuous, then for every `T` the maxima of `|X i j|` over
`j < ⌊c i T⌋` tend to `0` in probability; the maximum of an empty row is `0`. -/
theorem tendstoInProbability_sup_nnnorm_of_tendsto_sum_sq {X : ∀ i, ℕ → Ω i → ℝ}
    (h : ∀ t : ℝ≥0,
      TendstoInProbability μ (fun i ω ↦ ∑ j ∈ range ⌊c i * t⌋₊, X i j ω ^ 2) l (g t))
    (hg : Continuous g) (T : ℝ≥0) :
    TendstoInProbability μ
      (fun i ω ↦ (((range ⌊c i * T⌋₊).sup fun j ↦ ‖X i j ω‖₊ : ℝ≥0) : ℝ)) l 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_lt_floor_le_of_tendsto_sum (fun i j ω ↦ sq_nonneg (X i j ω)) h hg T
      (pow_pos hε 2)) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  lift ε to ℝ≥0 using hε.le
  rw [Set.mem_ofPred_eq, dist_zero_right, Real.norm_of_nonneg (NNReal.coe_nonneg _),
    NNReal.coe_le_coe, Finset.le_sup_iff (by simpa using hε)] at hω
  obtain ⟨j, hj, hεj⟩ := hω
  refine ⟨j, mem_range.1 hj, ?_⟩
  rw [← sq_abs (X i j ω)]
  exact pow_le_pow_left₀ ε.coe_nonneg (by exact_mod_cast hεj) 2

end Array

end TauCeti
