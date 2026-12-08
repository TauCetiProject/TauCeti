/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Evaluation
import TauCeti.Analysis.Matrix.Stochastic

/-!
# Discounted occupancy and performance difference

For a discount below one, the occupancy measure of a stationary policy is the law of the state
at an independent geometrically distributed time, starting at a specified initial state.
Its renewal equation relates integration against this law to one step of the state kernel.

The performance difference lemma expresses the change in value between stationary policies
as the integral of the old policy's advantage, averaged over the new policy's actions,
against the new policy's occupancy measure. Policy improvement also gives a pointwise lower
bound on the new value by the first evaluation update of the old value.

## References

* Sham Kakade and John Langford, *Approximately Optimal Approximate Reinforcement Learning*,
  ICML 2002, Lemma 6.1.
* Martin L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  Wiley, 1994, Proposition 6.4.1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (M : MDP S A) {γ : ℝ≥0} (π : S → PMF A) (s : S)

section Countable

variable [Countable S]

/-- The normalized discounted sum of the state marginals of a stationary policy started at
`s`. It is a probability measure for `γ < 1`. -/
def occupancy (γ : ℝ≥0) (π : S → PMF A) (s : S) : Measure S :=
  (1 - (γ : ℝ≥0∞)) • Measure.sum (fun n : ℕ ↦ (γ : ℝ≥0∞) ^ n • (M.stationaryKernel π ^ n) s)

/-- The discounted occupancy of a set is the weighted sum of its probabilities
at each time under the state kernel. -/
theorem occupancy_apply (t : Set S) :
    M.occupancy γ π s t =
      (1 - (γ : ℝ≥0∞)) * ∑' n : ℕ, (γ : ℝ≥0∞) ^ n * (M.stationaryKernel π ^ n) s t := by
  simp only [occupancy, smul_apply, smul_eq_mul,
    Measure.sum_apply _ (Set.to_countable t).measurableSet]

/-- Discounted occupancy is a probability measure when the discount is less than one. -/
theorem isProbabilityMeasure_occupancy (hγ : γ < 1) :
    IsProbabilityMeasure (M.occupancy γ π s) := by
  refine ⟨?_⟩
  have h : (γ : ℝ≥0∞) < 1 := by exact_mod_cast hγ
  simp only [M.occupancy_apply π s Set.univ, measure_univ, mul_one,
    ENNReal.tsum_geometric]
  exact ENNReal.mul_inv_cancel (ne_of_gt (tsub_pos_of_lt h)) (by simp)

open scoped ProbabilityTheory in
/-- At a positive time, the discounted occupancy measure is obtained by taking an initial
step in the state kernel and discounting by `γ`. The time-zero contribution is the remaining
mass at the initial state. -/
theorem occupancy_eq_smul_dirac_add :
    M.occupancy γ π s =
      (1 - (γ : ℝ≥0∞)) • Measure.dirac s +
        (γ : ℝ≥0∞) • (M.stationaryKernel π ∘ₘ M.occupancy γ π s) := by
  let κ := M.stationaryKernel π
  let c : ℝ≥0∞ := γ
  have hstep (n : ℕ) : κ ∘ₘ (κ ^ n) s = (κ ^ (n + 1)) s := by
    rw [pow_succ', Kernel.mul_def, Kernel.comp_apply]
  have hcomp : κ ∘ₘ M.occupancy γ π s =
      (1 - c) • Measure.sum (fun n : ℕ ↦ c ^ n • (κ ^ (n + 1)) s) := calc
    _ = (1 - c) • (κ ∘ₘ Measure.sum (fun n : ℕ ↦ c ^ n • (κ ^ n) s)) :=
      Measure.comp_smul _
    _ = (1 - c) • Measure.sum (fun n : ℕ ↦ κ ∘ₘ (c ^ n • (κ ^ n) s)) :=
      congrArg ((1 - c) • ·) (Measure.bind_sum _ _ κ.aemeasurable)
    _ = _ := by simp only [Measure.comp_smul, hstep]
  ext t ht
  calc
    M.occupancy γ π s t = (1 - c) * (∑' n : ℕ, c ^ n * (κ ^ n) s t) :=
      M.occupancy_apply π s t
    _ = (1 - c) * (Measure.dirac s t + c * ∑' n : ℕ, c ^ n * (κ ^ (n + 1)) s t) := by
      congr 1
      rw [tsum_eq_zero_add' (f := fun n : ℕ ↦ c ^ n * (κ ^ n) s t)
        CompleteLattice.summable, ← ENNReal.tsum_mul_left]
      simp only [pow_zero, one_mul, Kernel.one_apply, pow_succ', mul_assoc]
    _ = _ := by
      rw [hcomp]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.sum_apply _ ht, mul_add]
      exact congrArg ((1 - c) * Measure.dirac s t + ·) (mul_left_comm (1 - c) c _)

/-- At zero discount, the discounted occupancy is the point mass at the initial state. -/
@[simp]
theorem occupancy_zero : M.occupancy 0 π s = Measure.dirac s := by
  rw [M.occupancy_eq_smul_dirac_add]
  simp

section Trajectory

variable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

/-- The occupancy of a set is the discounted sum of the probabilities of visiting
that set under the state-action trajectory law. -/
theorem occupancy_apply_eq_tsum_trajLaw (t : Set S) :
    M.occupancy γ π s t = (1 - (γ : ℝ≥0∞)) * ∑' n : ℕ, (γ : ℝ≥0∞) ^ n *
      (HistoryPolicy.ofStationary π).trajLaw M.transKernel s {ω | (ω n).1 ∈ t} := by
  rw [M.occupancy_apply π s t]
  congr 1
  refine tsum_congr fun n ↦ congrArg ((γ : ℝ≥0∞) ^ n * ·) ?_
  have hm : Measurable (fun ω : ℕ → S × A ↦ fun i ↦ (ω i).1) :=
    Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have h := congrArg (fun μ : Measure (ℕ → S) ↦ μ.map (fun ω ↦ ω n) t)
    (M.trajLaw_ofStationary_map_state π s)
  rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _),
    Measure.map_map (measurable_pi_apply n) hm, Measure.map_apply
      ((measurable_pi_apply n).comp hm) (Set.to_countable t).measurableSet] at h
  exact h.symm

end Trajectory

open scoped ProbabilityTheory in
/-- Testing the occupancy renewal equation against a bounded function recovers its initial
value, scaled by `1 - γ`, after subtracting its discounted one-step expectation. -/
theorem integral_occupancy_sub_discount (hγ : γ < 1) (v : BoundedFn S) :
    (∫ x, v x - (γ : ℝ) * ∫ y, v y ∂M.stationaryKernel π x ∂M.occupancy γ π s) =
      (1 - (γ : ℝ)) * v s := by
  let μ := M.occupancy γ π s
  let κ := M.stationaryKernel π
  let : IsProbabilityMeasure μ := M.isProbabilityMeasure_occupancy π s hγ
  have hv (ν : Measure S) [IsFiniteMeasure ν] : Integrable v ν :=
    Integrable.of_bound (measurable_of_countable v).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun x ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero v x)
  have hvi : Integrable v ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact hv (κ ∘ₘ μ)
  have hcomp : (∫ y, v y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, v y ∂κ x ∂μ := by
    simpa only [Measure.comp_eq_comp_const_apply, Kernel.const_apply] using
      Kernel.integral_comp hvi
  have hi : Integrable (fun x ↦ ∫ y, v y ∂κ x) μ := by
    simpa only [Kernel.const_apply] using hvi.integral_comp
  have hc : (γ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hγ.le
  have hnorm : (1 - (γ : ℝ≥0∞)).toReal = 1 - (γ : ℝ) := by
    rw [ENNReal.toReal_sub_of_le hc (by simp), ENNReal.toReal_one, ENNReal.coe_toReal]
  have hrenew : (∫ x, v x ∂μ) = (1 - (γ : ℝ)) * v s +
      (γ : ℝ) * (∫ x, v x ∂(κ ∘ₘ μ)) := by
    have hμ : μ = (1 - (γ : ℝ≥0∞)) • Measure.dirac s + (γ : ℝ≥0∞) • (κ ∘ₘ μ) :=
      M.occupancy_eq_smul_dirac_add π s
    -- Apply linearity to the two finite measures in the renewal equation.
    conv_lhs => rw [hμ]
    rw [integral_add_measure ((hv (Measure.dirac s)).smul_measure (by simp))
      ((hv (κ ∘ₘ μ)).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
      integral_dirac, hnorm, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul]
  rw [integral_sub (hv μ) (hi.const_mul _), integral_const_mul, ← hcomp, hrenew,
    add_sub_cancel_right]

section Performance

variable [Fintype A]

/-- **Performance difference in Bellman form.** The change in value at `s` is the discounted
occupancy average of the improvement in the one-step evaluation of the old value. -/
theorem integral_bellmanEval_sub_value (hγ : γ < 1) (π' : S → PMF A) :
    (∫ x, M.bellmanEval γ π' (M.value γ π) x - M.value γ π x ∂M.occupancy γ π' s) =
      (1 - (γ : ℝ)) * (M.value γ π' s - M.value γ π s) := by
  let v := M.value γ π
  let w := M.value γ π'
  have h (x : S) :
      M.bellmanEval γ π' v x - v x =
        (w - v) x - (γ : ℝ) * ∫ y, (w - v) y ∂M.stationaryKernel π' x := by
    have hw : w x = M.bellmanEval γ π' w x := congrArg (fun f : BoundedFn S ↦ f x)
      (M.bellmanEval_value hγ π').symm
    have hi (f : BoundedFn S) : Integrable f (M.stationaryKernel π' x) :=
      Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun y ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f y)
    simp only [lp.coeFn_sub, Pi.sub_apply, integral_sub (hi w) (hi v)]
    rw [hw, M.bellmanEval_apply_eq_meanReward_add_integral,
      M.bellmanEval_apply_eq_meanReward_add_integral]
    ring
  calc
    _ = ∫ x, (w - v) x - (γ : ℝ) * ∫ y, (w - v) y ∂M.stationaryKernel π' x
        ∂M.occupancy γ π' s := integral_congr_ae (Eventually.of_forall h)
    _ = _ := by
      simpa only [lp.coeFn_sub, Pi.sub_apply] using
        M.integral_occupancy_sub_discount π' s hγ (w - v)

/-- **Performance difference lemma.** The difference in value between `π'` and `π` is
`1 / (1 - γ)` times the average advantage of the new actions relative to `π`, integrated
against the discounted occupancy measure of `π'`. -/
theorem performanceDifference (hγ : γ < 1) (π' : S → PMF A) :
    M.value γ π' s - M.value γ π s =
      (∫ x, ∑ a, (π' x a).toReal * (M.reward x a + (γ : ℝ) *
        M.expect (M.value γ π) x a - M.value γ π x) ∂M.occupancy γ π' s) / (1 - (γ : ℝ)) := by
  have h (x : S) :
      (∑ a, (π' x a).toReal * (M.reward x a + (γ : ℝ) *
        M.expect (M.value γ π) x a - M.value γ π x)) =
      M.bellmanEval γ π' (M.value γ π) x - M.value γ π x := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
      one_mul, bellmanEval_apply]
  simp only [h, M.integral_bellmanEval_sub_value π s hγ π']
  exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr (NNReal.coe_lt_one.mpr hγ).ne')).symm

/-- **Policy improvement.** A stationary policy whose evaluation update improves the old
value everywhere has value at least as large as the old policy's at every state. -/
theorem value_le_of_improve (hγ : γ < 1) (π' : S → PMF A)
    (h : ∀ x, M.value γ π x ≤ M.bellmanEval γ π' (M.value γ π) x) :
    M.value γ π s ≤ M.value γ π' s := by
  have hnonneg : 0 ≤ ∫ x, M.bellmanEval γ π' (M.value γ π) x - M.value γ π x
      ∂M.occupancy γ π' s := integral_nonneg fun x ↦ sub_nonneg.mpr (h x)
  rw [M.integral_bellmanEval_sub_value π s hγ π'] at hnonneg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (sub_pos.mpr (NNReal.coe_lt_one.mpr hγ)))

/-- If evaluating `π'` once at `V^π` improves it everywhere, the value of `π'` dominates that
first update at every state. -/
theorem bellmanEval_value_le_of_improve (hγ : γ < 1) (π' : S → PMF A)
    (h : ∀ x, M.value γ π x ≤ M.bellmanEval γ π' (M.value γ π) x) :
    M.bellmanEval γ π' (M.value γ π) s ≤ M.value γ π' s := by
  calc
    _ ≤ M.bellmanEval γ π' (M.value γ π') s :=
      M.bellmanEval_mono γ π' (fun x ↦ M.value_le_of_improve π x hγ π' h) s
    _ = _ := by rw [M.bellmanEval_value hγ π']

/-- **Strict policy improvement.** If the evaluation update improves the old value everywhere
and improves it strictly at `s`, the new value at `s` is strictly greater. -/
theorem value_lt_of_improve (hγ : γ < 1) (π' : S → PMF A)
    (h : ∀ x, M.value γ π x ≤ M.bellmanEval γ π' (M.value γ π) x)
    (hs : M.value γ π s < M.bellmanEval γ π' (M.value γ π) s) :
    M.value γ π s < M.value γ π' s :=
  hs.trans_le (M.bellmanEval_value_le_of_improve π s hγ π' h)

end Performance

end Countable

section Finite

variable [Fintype S] [DecidableEq S] [Fintype A]

/-- On a finite state space, the real mass from `s` to `t` is the corresponding entry of
the resolvent `(1 - γ P^π)⁻¹`, scaled by `1 - γ`. -/
theorem occupancy_real_singleton (hγ : γ < 1) (t : S) :
    (M.occupancy γ π s).real {t} =
      (1 - (γ : ℝ)) *
        Ring.inverse (1 - (γ : ℝ) • M.transMatrix (fun x a ↦ (π x a).toReal)) s t := by
  let κ := M.stationaryKernel π
  have hnorm : (1 - (γ : ℝ≥0∞)).toReal = 1 - (γ : ℝ) := by
    have hc : (γ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hγ.le
    rw [ENNReal.toReal_sub_of_le hc (by simp), ENNReal.toReal_one, ENNReal.coe_toReal]
  rw [measureReal_def, M.occupancy_apply π s {t},
    ENNReal.toReal_mul, hnorm, M.transMatrix_toReal_eq_transitionMatrix]
  refine congrArg ((1 - (γ : ℝ)) * ·) ?_
  rw [ENNReal.tsum_toReal_eq (fun n ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
  have h := Matrix.hasSum_pow_smul_of_mem_rowStochastic κ.transitionMatrix_mem_rowStochastic
    (c := (γ : ℝ)) (by simpa using NNReal.coe_lt_one.mpr hγ)
  have hentry := (Pi.hasSum.mp (Pi.hasSum.mp h s) t).tsum_eq
  simpa only [smul_pow, Matrix.smul_apply, smul_eq_mul, ← Kernel.transitionMatrix_pow,
    Kernel.transitionMatrix_apply, measureReal_def] using hentry

end Finite

end TauCeti.MDP
