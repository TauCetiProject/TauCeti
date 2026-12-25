/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.SmallPartition

/-!
# Invariant Gibbs measures are equilibrium states

Let `T` be a measurable map and `φ` a potential with a finite Gibbs measure `μ`. The Gibbs lower
bound for the masses of Bowen balls bounds the pressure sums of `φ` from above, so the topological
pressure `P` of `φ` is finite. On a compact metric space, if `T` and `φ` are continuous and `μ` is an
invariant probability, the Gibbs upper bound gives `μ` the entropy of an equilibrium state: every
atom of the length-`n` itinerary through a partition into small sets lies in a Bowen ball, so its
information is at least `n P - S_n φ - log K`. Integrating and dividing by `n` gives
`h_μ(T) ≥ P - ∫ φ dμ`.

## Main results

* `TauCeti.IsGibbsMeasure.exists_pressureNetSum_le`: the pressure sums are at most `C exp (n P)`.
* `TauCeti.IsGibbsMeasure.topologicalPressure_ne_top`: the pressure is finite.
* `TauCeti.IsGibbsMeasure.isEquilibriumState`: an invariant Gibbs probability is an equilibrium
  state.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
-/

public section

open Dynamics ExpGrowth Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.IsGibbsMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {T : X → X} {φ : X → ℝ}

/-- **Pressure sums of a potential with a Gibbs measure.** If a measurable map has a finite Gibbs
measure for `φ`, then at every scale `ε > 0` the pressure sums over the `(n, ε)`-nets are at most
`C exp (n P)`, where `P = (topologicalPressure T φ).toReal` and `C` does not depend on `n`. -/
theorem exists_pressureNetSum_le [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (h : IsGibbsMeasure T φ μ) (hT : Measurable T) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n ≤
      ENNReal.ofReal (C * Real.exp (n * (topologicalPressure T φ).toReal)) := by
  obtain ⟨K, hK, h⟩ := h.exists_inv_mul_exp_le_measureReal_dynEntourage_ball hε
  have hK₀ : 0 < K := one_pos.trans_le hK
  refine ⟨K * (μ.real univ + 1), by positivity, fun n hn ↦ pressureNetSum_le_iff.2 fun s hs ↦ ?_⟩
  let P := (topologicalPressure T φ).toReal
  let B (x : X) : Set X := (dynEntourage T {p | dist p.1 p.2 < ε} n).ball x
  have hB (x : X) : MeasurableSet (B x) :=
    have h : B x = ⋂ k < n, T^[k] ⁻¹' Metric.ball (T^[k] x) ε := by
      ext y
      simp [B, SetRel.mem_ball, mem_dynEntourage]
    h ▸ .iInter fun k ↦ .iInter fun _ ↦ hT.iterate k Metric.isOpen_ball.measurableSet
  -- The open Bowen balls lie in the closed ones, which are disjoint for the points of a net.
  have hsub (x : X) : B x ⊆ (dynEntourage T {p | dist p.1 p.2 ≤ ε} n).inv.ball x := fun y hy ↦ by
    simp only [B, SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq] at hy ⊢
    exact fun k hk ↦ dist_comm (T^[k] y) _ ▸ (hy k hk).le
  have hdisj : (s : Set X).PairwiseDisjoint B := hs.2.mono hsub
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle (x : X) : Real.exp (birkhoffSum T φ n x) ≤ K * Real.exp (n * P) * μ.real (B x) := by
    have hx := h x n hn
    rw [Real.exp_add, Real.exp_neg, inv_mul_le_iff₀ hK₀, inv_mul_le_iff₀ (Real.exp_pos _)] at hx
    exact hx.trans_eq (by ring)
  calc ∑ x ∈ s, Real.exp (birkhoffSum T φ n x)
      ≤ ∑ x ∈ s, K * Real.exp (n * P) * μ.real (B x) := Finset.sum_le_sum fun x _ ↦ hle x
    _ = K * Real.exp (n * P) * μ.real (⋃ x ∈ s, B x) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hdisj fun x _ ↦ hB x]
    _ ≤ K * Real.exp (n * P) * (μ.real univ + 1) := by
        gcongr
        exact (measureReal_mono (subset_univ _)).trans (by linarith)
    _ = K * (μ.real univ + 1) * Real.exp (n * P) := by ring

/-- **Finiteness of the pressure.** A potential with a finite Gibbs measure for a measurable map has
pressure `< ∞`. So for finite measures `TauCeti.IsGibbsMeasure` is never the degenerate condition in
which an infinite pressure is replaced by `0`. -/
theorem topologicalPressure_ne_top [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (h : IsGibbsMeasure T φ μ) (hT : Measurable T) : topologicalPressure T φ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (topologicalPressure T φ).toReal) ?_
  rw [topologicalPressure_eq_iSup_basis Metric.uniformity_basis_dist_le]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨C, hC, hle⟩ := h.exists_pressureNetSum_le hT hε
  rw [← topologicalPressure_eq_iSup_basis Metric.uniformity_basis_dist_le,
    netPressureEntourage_def]
  calc expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ ε})
      ≤ expGrowthSup fun n : ℕ ↦ ENNReal.ofReal C *
          EReal.exp (((topologicalPressure T φ).toReal : EReal) * n) := by
        refine expGrowthSup_eventually_monotone ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        refine (hle n hn).trans_eq ?_
        dsimp only
        rw [ENNReal.ofReal_mul hC.le, mul_comm (n : ℝ), ← EReal.coe_natCast, ← EReal.coe_mul,
          EReal.exp_coe]
    _ = _ := by
        rw [expGrowthSup_const_mul (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top,
          expGrowthSup_exp]

variable [CompactSpace X] [BorelSpace X] {μ : ProbabilityMeasure X}

omit [BorelSpace X] in
/-- If the mass of the Bowen balls `B_n(x, ε)` is at most `K exp (-n p + S_n φ x)`, then the
length-`n` itinerary of `x` through a partition into atoms of diameter less than `ε` has information
at least `n p - S_n φ x - log K`. -/
private theorem ofReal_le_atomInformation {ε K p : ℝ} (hK : 0 < K) {n : ℕ} {x : X}
    (h : (μ : Measure X).real ((dynEntourage T {p | dist p.1 p.2 < ε} n).ball x) ≤
      K * Real.exp (-(n * p) + birkhoffSum T φ n x))
    {ι : Type*} {a : X → ι} (ha : ∀ i, Metric.diam (a ⁻¹' {i}) < ε) :
    ENNReal.ofReal (n * p - birkhoffSum T φ n x - Real.log K) ≤ atomInformation
      ((μ : Measure X) (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) := by
  set A := iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x}
  by_cases h0 : (μ : Measure X) A = 0
  · simp [h0]
  have hsub : A ⊆ (dynEntourage T {p | dist p.1 p.2 < ε} n).ball x := by
    intro y hy
    simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq]
    intro k hk
    have he : a (T^[k] y) = a (T^[k] x) := by
      simpa only [iteratedPartitionLabel_apply] using congrFun hy ⟨k, hk⟩
    exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
      (by simpa using he) (by simp)).trans_lt (ha (a (T^[k] x)))
  have hlog := Real.log_le_log (ENNReal.toReal_pos h0 (measure_ne_top _ _))
    ((measureReal_mono hsub).trans h)
  rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [atomInformation_of_ne_zero h0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The Gibbs upper bound for the masses of small Bowen balls, integrated: the entropy of the
length-`n` itineraries through a partition into small atoms is at least `n (P - ∫ φ dμ) - log K`. -/
private theorem exists_ofReal_le_countablePartitionEntropy (h : IsGibbsMeasure T φ μ)
    (hμ : μ ∈ invariantProbabilities T) (hφ : Continuous φ) :
    ∃ (m : ℕ) (a : X → Fin m) (c : ℝ), Measurable a ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (n * ((topologicalPressure T φ).toReal - ∫ x, φ x ∂(μ : Measure X)) - c) ≤
        countablePartitionEntropy (μ : Measure X) (iteratedPartitionLabel T a n) := by
  have hT := mem_invariantProbabilities.1 hμ
  obtain ⟨ε, hε, h⟩ := isGibbsMeasure_iff_le.1 h
  obtain ⟨K, hK, h⟩ := h ε hε le_rfl
  have hK₀ : 0 < K := one_pos.trans_le hK
  obtain ⟨m, a, ha, hdiam, -⟩ := (μ : Measure X).exists_partition_diam_lt_null_frontier hε
  refine ⟨m, a, Real.log K, ha, fun n hn ↦ ?_⟩
  let P := (topologicalPressure T φ).toReal
  let f (x : X) : ℝ := n * P - birkhoffSum T φ n x - Real.log K
  have hφi : Integrable φ (μ : Measure X) := hφ.integrable_of_compactSpace
  have hS : Integrable (birkhoffSum T φ n) (μ : Measure X) :=
    integrable_finsetSum _ fun k _ ↦ (hT.iterate k).integrable_comp_of_integrable hφi
  have hf : ∫ x, f x ∂(μ : Measure X) = n * (P - ∫ x, φ x ∂(μ : Measure X)) - Real.log K := by
    have h₁ : ∫ x, f x ∂(μ : Measure X) =
        ∫ x, (n * P - birkhoffSum T φ n x) ∂(μ : Measure X) - Real.log K := by
      refine (integral_sub ((integrable_const _).sub hS) (integrable_const _)).trans ?_
      simp
    rw [h₁, integral_sub (integrable_const _) hS, hT.integral_birkhoffSum hφi]
    simp only [integral_const, probReal_univ, one_smul, nsmul_eq_mul]
    ring
  have hfi : Integrable f (μ : Measure X) :=
    ((integrable_const _).sub hS).sub (integrable_const _)
  calc ENNReal.ofReal (n * (P - ∫ x, φ x ∂(μ : Measure X)) - Real.log K)
      = ENNReal.ofReal (∫ x, f x ∂(μ : Measure X)) := by rw [hf]
    _ ≤ ENNReal.ofReal (∫ x, max (f x) 0 ∂(μ : Measure X)) :=
        ENNReal.ofReal_le_ofReal (integral_mono hfi hfi.pos_part fun x ↦ le_max_left _ _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X) := by
        rw [ofReal_integral_eq_lintegral_ofReal hfi.pos_part
          (Eventually.of_forall fun x ↦ le_max_right _ _)]
        simp
    _ ≤ ∫⁻ x, atomInformation ((μ : Measure X)
          (iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x})) ∂(μ : Measure X) :=
        lintegral_mono fun x ↦ ofReal_le_atomInformation hK₀ (h x n hn).2 hdiam
    _ = _ := lintegral_atomInformation_eq_countablePartitionEntropy
        (measurable_iteratedPartitionLabel hT.measurable ha n)

/-- **Invariant Gibbs measures are equilibrium states.** Let `T` be a continuous map of a compact
metric space and `φ` a continuous potential. An invariant probability that is a Gibbs measure for
`φ` satisfies `h_μ(T) + ∫ φ dμ = P(T, φ)`. Neither expansiveness nor specification is assumed. -/
theorem isEquilibriumState (h : IsGibbsMeasure T φ μ) (hμ : μ ∈ invariantProbabilities T)
    (hT : Continuous T) (hφ : Continuous φ) : IsEquilibriumState T φ μ := by
  have hμ' := mem_invariantProbabilities.1 hμ
  have := nonempty_of_isProbabilityMeasure (μ : Measure X)
  refine .of_mem_invariantProbabilities hμ
    ((measureEntropy_add_integral_le_topologicalPressure hμ' hT hφ).antisymm ?_)
  obtain ⟨m, a, c, ha, hle⟩ := h.exists_ofReal_le_countablePartitionEntropy hμ hφ
  let P := (topologicalPressure T φ).toReal
  let I := ∫ x, φ x ∂(μ : Measure X)
  have hrate : ENNReal.ofReal (P - I) ≤ partitionEntropyRate (μ : Measure X) T a := by
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (P - I - c / n)) atTop
        (𝓝 (ENNReal.ofReal (P - I))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c)
    refine le_of_tendsto_of_tendsto hlim (tendsto_partitionEntropyRate hμ' ha)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right (hle n hn) _)
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn₀]
    rw [sub_div, mul_div_cancel_left₀ _ hn₀.ne']
  have hent : ((P - I : ℝ) : EReal) ≤ (measureEntropy (μ : Measure X) T : EReal) := by
    refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (hrate.trans (partitionEntropyRate_le_measureEntropy_of_finite T ha)))
    rw [EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  calc topologicalPressure T φ = (P : EReal) :=
        (EReal.coe_toReal (h.topologicalPressure_ne_top hT.measurable)
          (topologicalPressure_ne_bot_of_nonempty T ⟨φ, hφ⟩)).symm
    _ = ((P - I : ℝ) : EReal) + (I : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
    _ ≤ _ := by gcongr

end TauCeti.IsGibbsMeasure
