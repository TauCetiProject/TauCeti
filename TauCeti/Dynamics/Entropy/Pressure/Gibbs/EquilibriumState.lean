/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Basic
import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.SmallPartition

/-!
# Invariant Gibbs measures are equilibrium states

Let `T` be a continuous map of a compact metric space, `φ` a continuous potential of pressure `P`,
and `μ` an invariant probability that is a Gibbs measure for `φ`. The Gibbs upper bound gives `μ`
the entropy of an equilibrium state: every atom of the length-`n` itinerary through a partition into
small sets lies in a Bowen ball, so its information is at least `n P - S_n φ - log K`. Integrating
and dividing by `n` gives `h_μ(T) ≥ P - ∫ φ dμ`.

## Main results

* `TauCeti.IsGibbsMeasure.isEquilibriumState`: an invariant Gibbs probability is an equilibrium
  state.

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974).
-/

public section

open Dynamics Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.IsGibbsMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {T : X → X} {φ : X → ℝ}
  [CompactSpace X]

omit [MeasurableSpace X] in
/-- The atom of `x` in the partition by length-`n` itineraries through sets of diameter less than
`ε` lies in the Bowen ball `B_n(x, ε)`. -/
private theorem preimage_iteratedPartitionLabel_subset_ball {ε : ℝ} (n : ℕ) (x : X) {ι : Type*}
    {a : X → ι} (ha : ∀ i, Metric.diam (a ⁻¹' {i}) < ε) :
    iteratedPartitionLabel T a n ⁻¹' {iteratedPartitionLabel T a n x} ⊆
      (dynEntourage T {p | dist p.1 p.2 < ε} n).ball x := by
  intro y hy
  simp only [SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq]
  intro k hk
  have he : a (T^[k] y) = a (T^[k] x) := by
    simpa only [iteratedPartitionLabel_apply] using congrFun hy ⟨k, hk⟩
  exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
    (by simpa using he) (by simp)).trans_lt (ha (a (T^[k] x)))

variable [BorelSpace X] {μ : ProbabilityMeasure X}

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
  have hS : Integrable (birkhoffSum T φ n) (μ : Measure X) := integrable_birkhoffSum hT hφi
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
  have hatom (x : X) : (μ : Measure X) (iteratedPartitionLabel T a n ⁻¹'
      {iteratedPartitionLabel T a n x}) ≤ ENNReal.ofReal (Real.exp (-f x)) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
    refine ((measureReal_mono (preimage_iteratedPartitionLabel_subset_ball n x hdiam)).trans
      (h x n hn).2).trans_eq ?_
    rw [show -f x = Real.log K + (-(n * P) + birkhoffSum T φ n x) by ring,
      Real.exp_add (Real.log K), Real.exp_log hK₀]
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
        lintegral_mono fun x ↦ ofReal_le_atomInformation (hatom x)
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
