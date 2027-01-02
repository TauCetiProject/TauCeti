/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Evaluation
public import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Analysis.Matrix.Stochastic

/-!
# The discounted occupancy measure and the performance difference lemma

For a discount `γ` and a randomized stationary policy `π` of a Markov decision process `M` on a
countable state space, the *discounted occupancy measure* of `π` from the state `s` is

  `M.occupancy γ π s = (1 - γ) ∑ₙ γ ^ n (κ^π) ^ n s`,

where `κ^π = M.stationaryKernel π` is the state kernel of `π`, so that `(κ^π) ^ n s` is the law
of the state at time `n`. It weighs each state by the discounted frequency with which the chain
of `π` visits it. For `γ < 1` it is a probability measure (`MDP.isProbabilityMeasure_occupancy`),
and integrating a bounded function against it averages the discounted laws of the states
(`MDP.integral_occupancy`). Its mass on a set `t` is `(1 - γ) ∑ₙ γ ^ n` times the probability that
the state at time `n` of the trajectory of `π` lies in `t`
(`MDP.occupancy_apply_eq_tsum_trajLaw`), and on a finite state space its masses at the points are
the entries of the row vector `(1 - γ) e_s (1 - γ P^π)⁻¹`, the visitation vector `MDP.visitation`
of the weight table of `π` (`MDP.occupancy_real_singleton`). If `π` moves deterministically along
`f`, the visit to `f^[n] s` at time `n` contributes the weight `(1 - γ) γ ^ n`, and the mass at a
state is the sum of the contributions of all visits to it
(`MDP.occupancy_eq_sum_smul_dirac_iterate`).

The occupancy measure turns the comparison of a bounded function `v` with the value `V^π` into
an average of the one-step defect `T^π v - v` of `v` (`MDP.value_sub_eq_integral_occupancy`):

  `V^π s - v s = (1 - γ)⁻¹ ∫ (T^π v - v) d(M.occupancy γ π s)`.

For `v = 0` this writes the value as `(1 - γ)⁻¹` times the occupancy average of the mean reward
(`MDP.value_eq_integral_occupancy`). For `v = V^σ`, the value of another stationary policy `σ`,
it is the **performance difference lemma** (`MDP.value_sub_value_eq_integral_occupancy`): the
difference of the values of `π` and `σ` is `(1 - γ)⁻¹` times the occupancy average under `π` of
the `π`-mean of the advantage `Q^σ(t, a) - V^σ t` of `σ`, where
`Q^σ(t, a) = reward t a + γ ∫ V^σ d(trans t a)`. This is the countable-state, measure-theoretic
counterpart of the matrix identity `MDP.objective_sub_objective` for finite weight tables. The
`π`-mean of the advantage of `π` itself is `0` (`MDP.sum_toReal_mul_sub_value_eq_zero`).

## References

* S. M. Kakade and J. Langford, *Approximately optimal approximate reinforcement learning*,
  ICML 2002: the discounted future state distribution, and Lemma 6.1 (the performance
  difference lemma).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology TauCeti.Probability
open scoped NNReal ENNReal

namespace TauCeti.MDP

open HistoryPolicy

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  (M : MDP S A)

/-! ### The occupancy measure -/

/-- The **discounted occupancy measure** `(1 - γ) ∑ₙ γ ^ n (κ^π) ^ n s` of a randomized stationary
policy `π` from the state `s`, where `κ^π = M.stationaryKernel π` is the state kernel of `π`. For
`γ < 1` it is a probability measure (`MDP.isProbabilityMeasure_occupancy`). -/
def occupancy (γ : ℝ≥0) (π : S → PMF A) (s : S) : Measure S :=
  (1 - (γ : ℝ≥0∞)) • Measure.sum fun n ↦ (γ : ℝ≥0∞) ^ n • (M.stationaryKernel π ^ n) s

/-- The occupancy measure is `1 - γ` times the sum of the laws `(κ^π) ^ n s` weighted by
`γ ^ n`. -/
theorem occupancy_def (γ : ℝ≥0) (π : S → PMF A) (s : S) :
    M.occupancy γ π s =
      (1 - (γ : ℝ≥0∞)) • Measure.sum fun n ↦ (γ : ℝ≥0∞) ^ n • (M.stationaryKernel π ^ n) s :=
  (rfl)

/-- The mass of a set under the occupancy measure is `(1 - γ) ∑ₙ γ ^ n (κ^π) ^ n s t`. -/
theorem occupancy_apply (γ : ℝ≥0) (π : S → PMF A) (s : S) (t : Set S) :
    M.occupancy γ π s t =
      (1 - (γ : ℝ≥0∞)) * ∑' n, (γ : ℝ≥0∞) ^ n * (M.stationaryKernel π ^ n) s t := by
  simp only [occupancy_def, FunLike.coe_smul, Pi.smul_apply,
    Measure.sum_apply _ t.to_countable.measurableSet, smul_eq_mul]

/-- For `γ ≤ 1` the real mass of a set under the occupancy measure is
`(1 - γ) ∑ₙ γ ^ n (κ^π) ^ n s t`, with real masses. -/
theorem occupancy_real_apply {γ : ℝ≥0} (hγ : γ ≤ 1) (π : S → PMF A) (s : S) (t : Set S) :
    (M.occupancy γ π s).real t =
      (1 - (γ : ℝ)) * ∑' n, (γ : ℝ) ^ n * ((M.stationaryKernel π ^ n) s).real t := by
  rw [measureReal_def, occupancy_apply, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (by exact_mod_cast hγ) ENNReal.one_ne_top,
    ENNReal.tsum_toReal_eq fun n ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
  simp [measureReal_def]

/-- For the discount `0` the occupancy measure is the Dirac measure at the initial state. -/
@[simp]
theorem occupancy_zero (π : S → PMF A) (s : S) : M.occupancy 0 π s = Measure.dirac s := by
  ext t
  rw [occupancy_apply, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp

/-- If from every state `s` each action that `π` may play leads to the state `f s`, then the
occupancy measure of `π` from `s` is the sum over `n` of the point masses at `f^[n] s` with the
weights `(1 - γ) γ ^ n`. -/
theorem occupancy_eq_sum_smul_dirac_iterate {π : S → PMF A} {f : S → S}
    (h : ∀ s, ∀ a ∈ (π s).support, M.trans s a = PMF.pure (f s)) (γ : ℝ≥0) (s : S) :
    M.occupancy γ π s = (1 - (γ : ℝ≥0∞)) • Measure.sum fun n ↦
      (γ : ℝ≥0∞) ^ n • Measure.dirac (f^[n] s) := by
  simp only [occupancy_def, M.stationaryKernel_eq_deterministic h, Kernel.deterministic_pow,
    Kernel.deterministic_apply]

/-- The sum of the laws `(κ^π) ^ n s` weighted by `γ ^ n` has total mass `(1 - γ)⁻¹`. -/
private theorem sum_pow_smul_stationaryKernel_univ (γ : ℝ≥0) (π : S → PMF A) (s : S) :
    (Measure.sum fun n ↦ (γ : ℝ≥0∞) ^ n • (M.stationaryKernel π ^ n) s) Set.univ =
      (1 - (γ : ℝ≥0∞))⁻¹ := by
  simp only [Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, ENNReal.tsum_geometric]

/-- For `γ < 1` the occupancy measure is a probability measure. -/
theorem isProbabilityMeasure_occupancy {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) (s : S) :
    IsProbabilityMeasure (M.occupancy γ π s) := by
  constructor
  rw [occupancy_def, FunLike.coe_smul, Pi.smul_apply, sum_pow_smul_stationaryKernel_univ,
    smul_eq_mul]
  refine ENNReal.mul_inv_cancel ?_ (ENNReal.sub_ne_top ENNReal.one_ne_top)
  exact (tsub_pos_of_lt (by exact_mod_cast hγ)).ne'

/-- The mass of a set `t` under the occupancy measure is `(1 - γ) ∑ₙ γ ^ n` times the
probability that the state at time `n` of the trajectory of `π` from `s` lies in `t`. -/
theorem occupancy_apply_eq_tsum_trajLaw [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (γ : ℝ≥0) (π : S → PMF A) (s : S) (t : Set S) :
    M.occupancy γ π s t = (1 - (γ : ℝ≥0∞)) * ∑' n, (γ : ℝ≥0∞) ^ n *
      (ofStationary π).trajLaw M.transKernel s {ω | (ω n).1 ∈ t} := by
  rw [occupancy_apply]
  congr 2
  ext n
  congr 1
  have hstate : Measurable fun (ω : ℕ → S × A) (m : ℕ) ↦ (ω m).1 := by fun_prop
  have h := congrArg (fun μ : Measure (ℕ → S) ↦ μ.map fun w ↦ w n)
    (M.trajLaw_ofStationary_map_state π s)
  rw [Measure.map_map (measurable_pi_apply n) hstate, Measure.markovChainLaw_map_eval,
    Measure.dirac_bind (Kernel.measurable _)] at h
  rw [← h, Measure.map_apply ((measurable_pi_apply n).comp hstate) t.to_countable.measurableSet]
  -- The preimage of `t` under the state at time `n` is the set on the right, by definition.
  rfl

/-- Integrating a bounded function against the occupancy measure averages its integrals against
the laws `(κ^π) ^ n s` with the weights `(1 - γ) γ ^ n`. -/
theorem integral_occupancy {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) (s : S) (f : BoundedFn S) :
    ∫ t, f t ∂(M.occupancy γ π s) =
      (1 - (γ : ℝ)) * ∑' n, (γ : ℝ) ^ n * ∫ t, f t ∂((M.stationaryKernel π ^ n) s) := by
  have hγ' : (γ : ℝ≥0∞) < 1 := by exact_mod_cast hγ
  have : IsFiniteMeasure (Measure.sum fun n ↦ (γ : ℝ≥0∞) ^ n • (M.stationaryKernel π ^ n) s) :=
    ⟨(M.sum_pow_smul_stationaryKernel_univ γ π s).trans_lt
      (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hγ'))⟩
  rw [occupancy_def, integral_smul_measure, integral_sum_measure (f.integrable _),
    ENNReal.toReal_sub_of_le hγ'.le ENNReal.one_ne_top, smul_eq_mul]
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_one]

/-- On a finite state space and for `γ < 1`, the mass of the occupancy measure from `s` at `s'` is
the entry at `s'` of the row vector `(1 - γ) e_s (1 - γ P^π)⁻¹`, the visitation vector of the
point mass at `s` for the weight table of `π`. -/
theorem occupancy_real_singleton [Fintype S] [Fintype A] [DecidableEq S] {γ : ℝ≥0} (hγ : γ < 1)
    (π : S → PMF A) (s s' : S) :
    (M.occupancy γ π s).real {s'} =
      M.visitation γ (Pi.single s 1) (fun s a ↦ (π s a).toReal) s' := by
  have hγr : |(γ : ℝ)| < 1 := by
    rw [abs_of_nonneg γ.coe_nonneg]
    exact_mod_cast hγ
  -- The resolvent is the entrywise sum of the Neumann series of `γ P^π`.
  have hN := Pi.hasSum.1 (Pi.hasSum.1 (Matrix.hasSum_pow_smul_of_mem_rowStochastic
    (transMatrix_mem_rowStochastic (M := M) (isChannel_toReal π)) hγr) s) s'
  simp [M.occupancy_real_apply hγ.le, visitation_def, ← hN.tsum_eq, smul_pow,
    stationaryKernel_pow_real_singleton]

/-! ### Values as occupancy averages -/

variable [Fintype A]

/-- For `γ < 1` the difference between the value of `π` and a bounded function `v` is the sum of
the discounted expected defects `T^π v - v` of `v` along the chain of `π`:
`V^π s - v s = ∑ₙ γ ^ n ∫ (T^π v - v) d((κ^π) ^ n s)`. -/
theorem hasSum_value_sub {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) (v : BoundedFn S) (s : S) :
    HasSum (fun n ↦ (γ : ℝ) ^ n *
        ∫ t, (M.bellmanEval γ π v t - v t) ∂((M.stationaryKernel π ^ n) s))
      (M.value γ π s - v s) := by
  set κ := M.stationaryKernel π
  set d : BoundedFn S := M.value γ π - v
  set g : BoundedFn S := M.bellmanEval γ π v - v
  have hγ1 : (γ : ℝ) < 1 := by exact_mod_cast hγ
  -- The difference `d = V^π - v` solves `d = g + γ κ^π d`.
  have hd : ∀ t, d t = g t + γ * ∫ x, d x ∂(κ t) := fun t ↦ by
    have hV := congrArg (· t) (M.bellmanEval_value hγ π)
    simp only [M.bellmanEval_apply_eq_meanReward_add_integral] at hV
    simp only [d, g, FunLike.coe_sub, Pi.sub_apply]
    rw [integral_sub (BoundedFn.integrable _ _) (BoundedFn.integrable _ _),
      M.bellmanEval_apply_eq_meanReward_add_integral]
    linarith
  -- Integrating this identity against `(κ^π) ^ n s` and splitting off the last step.
  have hstep : ∀ n, ∫ x, d x ∂((κ ^ n) s) =
      ∫ x, g x ∂((κ ^ n) s) + γ * ∫ x, d x ∂((κ ^ (n + 1)) s) := fun n ↦ by
    have hint : Integrable (fun x ↦ ∫ y, d y ∂(κ x)) ((κ ^ n) s) :=
      .of_bound (measurable_of_countable _).aestronglyMeasurable ‖d‖ (ae_of_all _ fun x ↦
        (Real.norm_eq_abs _).trans_le (d.abs_integral_le_norm (κ x)))
    -- `κ ^ (n + 1) = κ ∘ₖ κ ^ n`: first `n` steps, then one more.
    rw [pow_succ', Kernel.mul_def, Kernel.integral_comp (d.integrable _),
      integral_congr_ae (μ := (κ ^ n) s) (ae_of_all _ hd),
      integral_add (g.integrable _) (hint.const_mul _), integral_const_mul]
  -- The partial sums are `d s - γ ^ N ∫ d d((κ^π) ^ N s)`.
  have hpartial : ∀ N, ∑ n ∈ range N, (γ : ℝ) ^ n * ∫ x, g x ∂((κ ^ n) s) =
      d s - γ ^ N * ∫ x, d x ∂((κ ^ N) s) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, hstep N, pow_succ]
      ring
  -- The `n`-th discounted average of a bounded function `f` is at most `‖f‖ γ ^ n`.
  have hbound (f : BoundedFn S) (n : ℕ) :
      ‖(γ : ℝ) ^ n * ∫ x, f x ∂((κ ^ n) s)‖ ≤ ‖f‖ * γ ^ n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg γ.coe_nonneg n), mul_comm]
    gcongr
    exact f.abs_integral_le_norm _
  have hsummable : Summable fun n ↦ (γ : ℝ) ^ n * ∫ x, g x ∂((κ ^ n) s) :=
    .of_norm_bounded ((summable_geometric_of_lt_one γ.coe_nonneg hγ1).mul_left ‖g‖) (hbound g)
  have htail : Tendsto (fun N ↦ (γ : ℝ) ^ N * ∫ x, d x ∂((κ ^ N) s)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (hbound d) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one γ.coe_nonneg hγ1).const_mul ‖d‖
  have h := hsummable.hasSum_iff_tendsto_nat.2 (by
    simp_rw [hpartial]
    simpa using tendsto_const_nhds.sub htail)
  simpa [d, g, FunLike.coe_sub] using h

/-- For `γ < 1` the difference between the value of `π` and a bounded function `v` is
`(1 - γ)⁻¹` times the average of the one-step defect `T^π v - v` against the occupancy measure:
`V^π s - v s = (1 - γ)⁻¹ ∫ (T^π v - v) d(M.occupancy γ π s)`. -/
theorem value_sub_eq_integral_occupancy {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A)
    (v : BoundedFn S) (s : S) :
    M.value γ π s - v s =
      (1 - (γ : ℝ))⁻¹ * ∫ t, (M.bellmanEval γ π v t - v t) ∂(M.occupancy γ π s) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hγ.ne')
  have h := M.integral_occupancy hγ π s (M.bellmanEval γ π v - v)
  simp only [FunLike.coe_sub, Pi.sub_apply] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hγ', one_mul, (M.hasSum_value_sub hγ π v s).tsum_eq]

/-- For `γ < 1` the value of `π` is `(1 - γ)⁻¹` times the average of its mean reward
`r^π t = ∑ a, π t a * reward t a` against the occupancy measure. -/
theorem value_eq_integral_occupancy {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) (s : S) :
    M.value γ π s = (1 - (γ : ℝ))⁻¹ *
      ∫ t, M.meanReward (fun s a ↦ (π s a).toReal) t ∂(M.occupancy γ π s) := by
  have h := M.value_sub_eq_integral_occupancy hγ π 0 s
  simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero, bellmanEval_apply, expect_zero, mul_zero,
    add_zero] at h
  simpa [mul_comm] using h

/-- **The performance difference lemma.** For `γ < 1` and randomized stationary policies `π` and
`σ`, the difference of their values from `s` is `(1 - γ)⁻¹` times the average, against the
occupancy measure of `π` from `s`, of the `π`-mean of the advantage `Q^σ(t, a) - V^σ t` of `σ`,
where `Q^σ(t, a) = reward t a + γ ∫ V^σ d(trans t a)`. -/
theorem value_sub_value_eq_integral_occupancy {γ : ℝ≥0} (hγ : γ < 1) (π σ : S → PMF A) (s : S) :
    M.value γ π s - M.value γ σ s = (1 - (γ : ℝ))⁻¹ * ∫ t, ∑ a, (π t a).toReal *
      (M.reward t a + γ * M.expect (M.value γ σ) t a - M.value γ σ t) ∂(M.occupancy γ π s) := by
  rw [M.value_sub_eq_integral_occupancy hγ π (M.value γ σ) s]
  congr 2
  ext t
  simp only [bellmanEval_apply, mul_sub, sum_sub_distrib, ← sum_mul, (π t).sum_toReal_eq_one,
    one_mul]

end TauCeti.MDP
