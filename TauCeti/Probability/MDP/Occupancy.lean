/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Evaluation
import TauCeti.Analysis.Matrix.Stochastic
import TauCeti.MeasureTheory.Function.L1Space.LpSequence
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Discounted occupancy of a stationary policy

The discounted occupancy measure of a stationary policy is the geometric mixture of the laws
of the state at each time, starting from a given state. Its weights are `(1 - γ) * γ ^ n`,
so for `γ < 1` it is a probability measure. On a finite state space its singleton masses
are the entries of the visitation vector `MDP.visitation`. The flow equation expresses
occupancy in terms of the initial mass and its one-step propagation. Integrating that equation
gives the performance difference identity for two stationary policies.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, §6.9.4.
* S. M. Kakade and J. Langford, *Approximately optimal approximate reinforcement learning*,
  ICML 2002, Lemma 6.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  (M : MDP S A)

/-- The normalized discounted mixture of the state laws of the stationary policy `π` from `s`.
For `γ < 1` this is a probability measure. For `1 ≤ γ` the normalizing factor is zero. -/
def occupancy (γ : ℝ≥0) (π : S → PMF A) (s : S) : Measure S :=
  (1 - (γ : ℝ≥0∞)) • Measure.sum (fun n : ℕ ↦ (γ : ℝ≥0∞) ^ n • (M.stationaryKernel π ^ n) s)

/-- The occupancy measure is the normalized sum of the discounted kernel powers. -/
theorem occupancy_def (γ : ℝ≥0) (π : S → PMF A) (s : S) :
    M.occupancy γ π s =
      (1 - (γ : ℝ≥0∞)) • Measure.sum (fun n : ℕ ↦ (γ : ℝ≥0∞) ^ n • (M.stationaryKernel π ^ n) s) :=
  (rfl)

/-- The occupancy of a measurable set is the discounted sum of the probabilities of visiting it
at each time. -/
theorem occupancy_apply (γ : ℝ≥0) (π : S → PMF A) (s : S) (t : Set S) :
    M.occupancy γ π s t = (1 - (γ : ℝ≥0∞)) *
      ∑' n : ℕ, (γ : ℝ≥0∞) ^ n * (M.stationaryKernel π ^ n) s t := by
  simp only [occupancy_def, smul_apply,
    Measure.sum_apply _ (MeasurableSet.of_discrete : MeasurableSet t), smul_eq_mul]

/-- With a discount strictly less than one, the occupancy measure has total mass one. -/
theorem isProbabilityMeasure_occupancy {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) (s : S) :
    IsProbabilityMeasure (M.occupancy γ π s) where
  measure_univ := by
    rw [M.occupancy_apply γ π s Set.univ]
    simp only [measure_univ, mul_one, ENNReal.tsum_geometric]
    exact ENNReal.mul_inv_cancel (tsub_pos_of_lt (by exact_mod_cast hγ)).ne'
      ((tsub_le_self : 1 - (γ : ℝ≥0∞) ≤ 1).trans_lt ENNReal.one_lt_top).ne

/-- At discount one or above, the nonnegative normalization factor vanishes. -/
@[simp]
theorem occupancy_eq_zero_of_one_le {γ : ℝ≥0} (hγ : 1 ≤ γ) (π : S → PMF A) (s : S) :
    M.occupancy γ π s = 0 := by
  rw [occupancy_def, tsub_eq_zero_of_le (by exact_mod_cast hγ), zero_smul]

instance (γ : ℝ≥0) (π : S → PMF A) (s : S) : IsFiniteMeasure (M.occupancy γ π s) := by
  rcases lt_or_ge γ 1 with hγ | hγ
  · have := M.isProbabilityMeasure_occupancy hγ π s
    infer_instance
  · rw [M.occupancy_eq_zero_of_one_le hγ]
    infer_instance

/-- At discount zero the occupancy measure is concentrated at the initial state. -/
@[simp]
theorem occupancy_zero (π : S → PMF A) (s : S) : M.occupancy 0 π s = Measure.dirac s := by
  ext t _
  rw [M.occupancy_apply 0 π s t, ENNReal.coe_zero,
    tsum_eq_zero_add' CompleteLattice.summable]
  simp

/-- Occupancy is the geometric mixture of the state marginals of the controlled trajectory. -/
theorem occupancy_apply_eq_tsum_trajLaw [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (γ : ℝ≥0) (π : S → PMF A) (s : S) (t : Set S) :
    M.occupancy γ π s t = (1 - (γ : ℝ≥0∞)) *
      ∑' n : ℕ, (γ : ℝ≥0∞) ^ n *
        (HistoryPolicy.ofStationary π).trajLaw M.transKernel s {ω | (ω n).1 ∈ t} := by
  rw [M.occupancy_apply γ π s t]
  congr 1
  apply tsum_congr
  intro n
  congr 1
  have hstate : Measurable (fun ω : ℕ → S × A ↦ fun k : ℕ ↦ (ω k).1) :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have h := congrArg (fun ν : Measure (ℕ → S) ↦ ν.map (fun ω ↦ ω n))
    (M.trajLaw_ofStationary_map_state π s)
  rw [Measure.map_map (measurable_pi_apply n) hstate, Measure.markovChainLaw_map_eval,
    Measure.dirac_bind (Kernel.measurable _)] at h
  rw [← h, Measure.map_apply ((measurable_pi_apply n).comp hstate)
    (MeasurableSet.of_discrete : MeasurableSet t)]
  rfl

/-- For a discount at most one, the real occupancy of a measurable set is the
geometrically weighted sum of the real probabilities of visiting it. -/
theorem occupancy_real_apply {γ : ℝ≥0} (hγ : γ ≤ 1) (π : S → PMF A) (s : S) (t : Set S) :
    (M.occupancy γ π s).real t = (1 - (γ : ℝ)) *
      ∑' n : ℕ, (γ : ℝ) ^ n * ((M.stationaryKernel π ^ n) s).real t := by
  have hsum := ENNReal.tsum_toReal_eq
    (f := fun n : ℕ ↦ (γ : ℝ≥0∞) ^ n * (M.stationaryKernel π ^ n) s t)
    (fun n ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top ((M.stationaryKernel π ^ n) s) t))
  rw [measureReal_def, M.occupancy_apply γ π s t, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (by exact_mod_cast hγ) ENNReal.one_ne_top, hsum]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_one,
    measureReal_def]

/-- Discounted occupancy satisfies the flow equation: the initial mass plus the discounted
one-step propagation of the occupancy measure. -/
theorem occupancy_eq_dirac_add_comp (γ : ℝ≥0) (π : S → PMF A) (s : S) :
    M.occupancy γ π s = (1 - (γ : ℝ≥0∞)) • Measure.dirac s +
      (γ : ℝ≥0∞) • (M.stationaryKernel π ∘ₘ M.occupancy γ π s) := by
  ext t ht
  rw [M.occupancy_apply γ π s t, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [add_apply, smul_apply, smul_eq_mul, pow_zero, one_mul, Kernel.one_apply,
    mul_add, occupancy_def, Measure.comp_smul,
    Measure.bind_apply ht (Kernel.aemeasurable _)]
  congr 1
  -- Propagating the law at time n gives the law at time n + 1.
  simp_rw [lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, pow_succ',
    Kernel.mul_def, Kernel.comp_apply' _ _ _ ht, mul_assoc, ENNReal.tsum_mul_left]
  ac_rfl

/-- Integrating the discounted flow equation gives the initial contribution and the integral
of the one-step conditional mean. -/
theorem integral_occupancy {γ : ℝ≥0} (hγ : γ ≤ 1) (π : S → PMF A) (s : S)
    (v : BoundedFn S) :
    ∫ x, v x ∂(M.occupancy γ π s) =
      (1 - (γ : ℝ)) * v s +
        γ * ∫ x, (∫ y, v y ∂(M.stationaryKernel π x)) ∂(M.occupancy γ π s) := by
  have hcomp : Integrable v (M.stationaryKernel π ∘ₘ M.occupancy γ π s) :=
    lp.integrable_of_aestronglyMeasurable v (measurable_of_countable v).aestronglyMeasurable
  have hdirac : Integrable v (Measure.dirac s) := integrable_dirac (by simp)
  have hflow : M.occupancy γ π s = (1 - γ) • Measure.dirac s +
      γ • (M.stationaryKernel π ∘ₘ M.occupancy γ π s) := by
    simpa only [← ENNReal.coe_one, ← ENNReal.coe_sub, Measure.coe_nnreal_smul] using
      M.occupancy_eq_dirac_add_comp γ π s
  conv_lhs => rw [hflow]
  rw [integral_add_measure hdirac.smul_measure_nnreal hcomp.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    Measure.integral_bind (Kernel.aemeasurable _) hcomp, integral_dirac]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_sub hγ, NNReal.coe_one]

/-- The mean Bellman residual of a bounded baseline under discounted occupancy is the
difference between the policy value and that baseline, scaled by `1 - γ`. -/
theorem integral_bellmanEval_sub_occupancy [Fintype A] {γ : ℝ≥0} (hγ : γ ≤ 1)
    (π : S → PMF A) (s : S) (v : BoundedFn S) :
    ∫ x, (M.bellmanEval γ π v x - v x) ∂(M.occupancy γ π s) =
      (1 - (γ : ℝ)) * (M.value γ π s - v s) := by
  rcases hγ.lt_or_eq with hlt | rfl
  · let d := M.value γ π - v
    have hd (x : S) : d x = M.value γ π x - v x := by simp [d]
    have hv (μ : Measure S) [IsFiniteMeasure μ] (w : BoundedFn S) : Integrable w μ :=
      lp.integrable_of_aestronglyMeasurable w (measurable_of_countable w).aestronglyMeasurable
    have hres (x : S) : M.bellmanEval γ π v x - v x =
        d x - γ * ∫ y, d y ∂(M.stationaryKernel π x) := by
      simp only [hd, M.bellmanEval_apply_eq_meanReward_add_integral,
        integral_sub (hv _ (M.value γ π)) (hv _ v)]
      have hvalue := congrArg (fun w : BoundedFn S ↦ w x) (M.bellmanEval_value hlt π)
      rw [M.bellmanEval_apply_eq_meanReward_add_integral] at hvalue
      linarith
    have hint := Measure.integrable_integral_bind (Kernel.aemeasurable (M.stationaryKernel π))
      (hv (M.stationaryKernel π ∘ₘ M.occupancy γ π s) d)
    simp_rw [hres]
    rw [integral_sub (hv _ d) (hint.const_mul _), integral_const_mul,
      M.integral_occupancy hγ π s d, hd]
    ring
  · simp

/-- **Performance difference.** The difference of the values of two stationary policies is
the mean advantage of the baseline policy under the new policy's discounted occupancy,
divided by `1 - γ`. -/
theorem value_sub_value_eq_inv_mul_integral_occupancy [Fintype A] {γ : ℝ≥0} (hγ : γ < 1)
    (π π' : S → PMF A) (s : S) :
    M.value γ π' s - M.value γ π s =
      (1 - (γ : ℝ))⁻¹ * ∫ x, (∑ a, (π' x a).toReal *
        (M.reward x a + γ * M.expect (M.value γ π) x a - M.value γ π x))
        ∂(M.occupancy γ π' s) := by
  have hsum (x : S) : (∑ a, (π' x a).toReal *
      (M.reward x a + γ * M.expect (M.value γ π) x a - M.value γ π x)) =
      M.bellmanEval γ π' (M.value γ π) x - M.value γ π x := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (isPolicy_toReal π').sum_eq_one, one_mul, bellmanEval_apply]
  simp_rw [hsum]
  rw [M.integral_bellmanEval_sub_occupancy hγ.le π' s (M.value γ π), ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.2 (NNReal.coe_lt_one.2 hγ).ne'), one_mul]

section Finite

variable [Fintype S] [Fintype A] [DecidableEq S]

/-- The singleton masses of occupancy are the discounted visitation vector of the point mass
at the starting state. This vector is `(1 - γ) e_s (1 - γ P^π)⁻¹`. -/
theorem occupancy_real_singleton {γ : ℝ≥0} (hγ : γ ≤ 1) (π : S → PMF A) (s s' : S) :
    (M.occupancy γ π s).real {s'} =
      M.visitation γ (Pi.single s 1) (fun x a ↦ (π x a).toReal) s' := by
  rcases hγ.lt_or_eq with hlt | rfl
  · have hγ' : |(γ : ℝ)| < 1 := by simpa [abs_of_nonneg γ.coe_nonneg] using hlt
    have hgeom := Matrix.hasSum_pow_smul_of_mem_rowStochastic
      (M.stationaryKernel π).transitionMatrix_mem_rowStochastic hγ'
    have hentry := (Pi.hasSum.mp (Pi.hasSum.mp hgeom s) s').tsum_eq
    rw [M.occupancy_real_apply hγ π s {s'}, visitation_def,
      M.transMatrix_toReal_eq_transitionMatrix]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.single_one_vecMul, Matrix.row_apply]
    congr 1
    simpa only [smul_pow, Matrix.smul_apply, smul_eq_mul, ← Kernel.transitionMatrix_pow,
      Kernel.transitionMatrix_apply] using hentry
  · simp [visitation_def]

end Finite

end TauCeti.MDP
