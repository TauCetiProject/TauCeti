/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Policy
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic

/-!
# The importance-weighted estimator and the Exp3 policy

For a vector `p : ι → ℝ` of sampling probabilities, the loss-based importance-weighted estimate of
the reward of the arm `a`, after the arm `b` was played and gave the reward `x`, is
`1 - [b = a] (1 - x) / p a` (`TauCeti.Bandit.importanceWeightedEstimate`). Its average over
`b ~ p` is the reward of `a`, whatever the rewards of the other arms
(`TauCeti.Bandit.sum_mul_importanceWeightedEstimate`), and it is at most `1` when `x ≤ 1`.

Exp3 with learning rate `η` keeps the sums `TauCeti.Bandit.exp3Est η t ω a` of these estimates over
the rounds before `t` and samples the arm of round `t` from their softmax
`TauCeti.Bandit.exp3Prob η t ω`. A policy is the Exp3 policy (`TauCeti.Bandit.IsExp3`) if it plays
the uniform law in round `0` and `exp3Prob η (n + 1) ω` after the history through round `n`; for
every `η` there is exactly one such policy (`TauCeti.Bandit.isExp3_iff_eq_exp3Policy`).

## Main statements

* `TauCeti.Bandit.dependsOn_exp3Est`, `TauCeti.Bandit.dependsOn_exp3Prob`: the estimates and the
  probabilities of round `t` are functions of the rounds before `t`.
* `TauCeti.Bandit.exp3Prob_pos`, `TauCeti.Bandit.sum_exp3Prob`: the sampling probabilities form a
  probability vector with no zero coordinate.
* `TauCeti.Bandit.IsExp3.lintegral_envLaw`: under the Exp3 policy and any environment, the arm of
  round `t` is drawn from `exp3Prob η t ω` given the earlier rounds.
* `TauCeti.Bandit.IsExp3.integral_exp3Est_succ_sub`, `TauCeti.Bandit.IsExp3.integral_exp3Est`:
  unbiasedness. The expected increment of the estimate of the arm `a` in round `t` is the mean of
  the reward law of `a` in round `t`, so `E (exp3Est η n ω a)` is the sum of these means over the
  rounds `t < n`. For an oblivious adversary, whose reward laws are the point masses at a reward
  table `x t a`, this is `∑ t < n, x t a`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), equations (11.6) and (11.7) and
  Algorithm 9.
* S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and nonstochastic multi-armed
  bandit problems*, Found. Trends Mach. Learn. **5** (2012), Section 3.1, in terms of losses.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Bandit

variable {ι : Type*}

/-! ### The importance-weighted estimate -/

section Estimate

variable [DecidableEq ι]

/-- The loss-based importance-weighted estimate of the reward of the arm `a`, for the sampling
probabilities `p`, after the arm `b` was played and gave the reward `x`:
`1 - [b = a] (1 - x) / p a`. -/
def importanceWeightedEstimate (p : ι → ℝ) (a b : ι) (x : ℝ) : ℝ :=
  1 - if b = a then (1 - x) / p a else 0

/-- Unfolding `TauCeti.Bandit.importanceWeightedEstimate`. -/
theorem importanceWeightedEstimate_def (p : ι → ℝ) (a b : ι) (x : ℝ) :
    importanceWeightedEstimate p a b x = 1 - if b = a then (1 - x) / p a else 0 :=
  (rfl)

variable {p : ι → ℝ} {a b : ι} {x : ℝ}

/-- The estimate of the played arm. -/
@[simp]
theorem importanceWeightedEstimate_self :
    importanceWeightedEstimate p a a x = 1 - (1 - x) / p a := by
  simp [importanceWeightedEstimate_def]

/-- The estimate of an arm that was not played is `1`. -/
@[simp]
theorem importanceWeightedEstimate_of_ne (h : b ≠ a) : importanceWeightedEstimate p a b x = 1 := by
  simp [importanceWeightedEstimate_def, h]

/-- The estimate is at most `1` when the reward is at most `1` and the probability of the arm is
nonnegative. -/
theorem importanceWeightedEstimate_le_one (hp : 0 ≤ p a) (hx : x ≤ 1) :
    importanceWeightedEstimate p a b x ≤ 1 := by
  rw [importanceWeightedEstimate_def, sub_le_self_iff]
  split_ifs
  exacts [div_nonneg (sub_nonneg.2 hx) hp, le_rfl]

/-- The importance-weighted estimate as `1` minus an importance-weighted function of the reward. -/
private theorem importanceWeightedEstimate_eq_one_sub_ite (p : ι → ℝ) (a b : ι) (x : ℝ) :
    importanceWeightedEstimate p a b x = 1 - if b = a then (p a)⁻¹ • (1 - x) else 0 := by
  simp [importanceWeightedEstimate_def, smul_eq_mul, div_eq_inv_mul]

variable [Fintype ι]

/-- **Unbiasedness of the importance-weighted estimate.** If `p` is a probability vector with
`p a ≠ 0`, the average over `b ~ p` of the estimate of the arm `a` after the reward `y b` of the
played arm `b` is `y a`. -/
theorem sum_mul_importanceWeightedEstimate (hp : p a ≠ 0) (hsum : ∑ b, p b = 1) (y : ι → ℝ) :
    ∑ b, p b * importanceWeightedEstimate p a b (y b) = y a := by
  simp_rw [importanceWeightedEstimate_def, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib,
    hsum, sum_ite_eq', mem_univ, ite_true, mul_div_cancel₀ _ hp]
  ring

/-- The `p`-weighted sum over the arms of `1` minus the estimates, after the arm `b` gave the
reward `x`, is `1 - x` when `p b ≠ 0`. -/
theorem sum_mul_one_sub_importanceWeightedEstimate (hp : p b ≠ 0) (x : ℝ) :
    ∑ a, p a * (1 - importanceWeightedEstimate p a b x) = 1 - x := by
  simp_rw [importanceWeightedEstimate_def, sub_sub_cancel, mul_ite, mul_zero, sum_ite_eq,
    mem_univ, ite_true, mul_div_cancel₀ _ hp]

/-- If `p` is a probability vector with no zero coordinate, the average over `b ~ p` of the sum
over the arms of `1` minus the estimates, after the reward `y b` of the played arm `b`, is
`∑ a, (1 - y a)`. -/
theorem sum_mul_sum_one_sub_importanceWeightedEstimate (hp : ∀ a, p a ≠ 0) (hsum : ∑ b, p b = 1)
    (y : ι → ℝ) :
    ∑ b, p b * ∑ a, (1 - importanceWeightedEstimate p a b (y b)) = ∑ a, (1 - y a) := by
  simp_rw [mul_sum, mul_sub, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_sub_distrib, hsum, sum_mul_importanceWeightedEstimate (hp a) hsum]

end Estimate

/-! ### The Exp3 estimates and sampling probabilities -/

section Exp3

variable [DecidableEq ι] [Fintype ι]

/-- The estimated cumulative rewards of Exp3 with learning rate `η` before round `t`: `0` before
round `0`, and in round `t` each arm `a` adds the importance-weighted estimate of its reward for
the sampling probabilities of round `t`, the softmax of `η` times the estimates before round
`t`. -/
def exp3Est (η : ℝ) : ℕ → (ℕ → ι × ℝ) → ι → ℝ
  | 0, _, _ => 0
  | t + 1, ω, a => exp3Est η t ω a +
      importanceWeightedEstimate (softmax fun b ↦ η * exp3Est η t ω b) a (ω t).1 (ω t).2

/-- The sampling probabilities of Exp3 with learning rate `η` in round `t`: the softmax of `η`
times the estimated cumulative rewards before round `t`. -/
def exp3Prob (η : ℝ) (t : ℕ) (ω : ℕ → ι × ℝ) : ι → ℝ :=
  softmax fun a ↦ η * exp3Est η t ω a

variable {η : ℝ} {t : ℕ} {ω : ℕ → ι × ℝ} {a : ι}

/-- Unfolding `TauCeti.Bandit.exp3Prob`. -/
theorem exp3Prob_def (η : ℝ) (t : ℕ) (ω : ℕ → ι × ℝ) :
    exp3Prob η t ω = softmax fun a ↦ η * exp3Est η t ω a :=
  (rfl)

/-- The sampling probabilities of Exp3 in coordinates. -/
theorem exp3Prob_apply :
    exp3Prob η t ω a = Real.exp (η * exp3Est η t ω a) / ∑ b, Real.exp (η * exp3Est η t ω b) := by
  rw [exp3Prob_def, softmax_apply]

/-- The estimates before round `0` vanish. -/
@[simp]
theorem exp3Est_zero : exp3Est η 0 ω a = 0 := by
  rw [exp3Est]

/-- In round `t`, the estimate of each arm increases by its importance-weighted estimate for the
sampling probabilities of round `t`. -/
theorem exp3Est_succ :
    exp3Est η (t + 1) ω a =
      exp3Est η t ω a + importanceWeightedEstimate (exp3Prob η t ω) a (ω t).1 (ω t).2 := by
  rw [exp3Est, exp3Prob_def]

/-- The estimate before round `n` is the sum of the importance-weighted estimates of the rounds
`t < n`. -/
theorem exp3Est_eq_sum (n : ℕ) :
    exp3Est η n ω a =
      ∑ t ∈ range n, importanceWeightedEstimate (exp3Prob η t ω) a (ω t).1 (ω t).2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [exp3Est_succ, ih, sum_range_succ]

/-- Every sampling probability of Exp3 is positive. -/
theorem exp3Prob_pos : 0 < exp3Prob η t ω a := by
  rw [exp3Prob_def]
  exact softmax_pos _ a

/-- The sampling probabilities of Exp3 sum to one. -/
@[simp]
theorem sum_exp3Prob [Nonempty ι] : ∑ a, exp3Prob η t ω a = 1 := by
  rw [exp3Prob_def, sum_softmax]

/-- In round `0`, Exp3 samples every arm with probability `1 / K`. -/
@[simp]
theorem exp3Prob_zero : exp3Prob η 0 ω a = (Fintype.card ι : ℝ)⁻¹ := by
  simp [exp3Prob_def]

/-- With learning rate `0`, Exp3 samples every arm with probability `1 / K` in every round. -/
@[simp]
theorem exp3Prob_zero_left : exp3Prob 0 t ω a = (Fintype.card ι : ℝ)⁻¹ := by
  simp [exp3Prob_def]

/-- The increment of an estimate in a round whose reward is at most `1` is at most `1`. -/
theorem exp3Est_succ_sub_le_one (hx : (ω t).2 ≤ 1) :
    exp3Est η (t + 1) ω a - exp3Est η t ω a ≤ 1 := by
  rw [exp3Est_succ, add_sub_cancel_left]
  exact importanceWeightedEstimate_le_one exp3Prob_pos.le hx

/-- The estimates before round `t` depend only on the rounds before `t`. -/
theorem dependsOn_exp3Est (η : ℝ) (t : ℕ) : DependsOn (exp3Est (ι := ι) η t) (Set.Iio t) := by
  induction t with
  | zero => exact fun _ _ _ ↦ by funext a; simp
  | succ t ih =>
    intro ω ω' h
    have h' : exp3Est η t ω = exp3Est η t ω' := ih fun i hi ↦ h i (Set.mem_Iio.2 (hi.out.trans
      t.lt_succ_self))
    funext a
    simp only [exp3Est_succ, exp3Prob_def, h', h t (Set.mem_Iio.2 t.lt_succ_self)]

/-- The sampling probabilities of round `t` depend only on the rounds before `t`. -/
theorem dependsOn_exp3Prob (η : ℝ) (t : ℕ) : DependsOn (exp3Prob (ι := ι) η t) (Set.Iio t) :=
  fun _ _ h ↦ by rw [exp3Prob_def, exp3Prob_def, dependsOn_exp3Est η t h]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The estimates before round `t` are a measurable function of the trajectory. -/
@[fun_prop]
theorem measurable_exp3Est (η : ℝ) (t : ℕ) : Measurable (exp3Est (ι := ι) η t) := by
  induction t with
  | zero =>
    have h : exp3Est (ι := ι) η 0 = fun _ _ ↦ 0 := funext fun _ ↦ funext fun _ ↦ exp3Est_zero
    rw [h]
    exact measurable_const
  | succ t ih =>
    have hp : Measurable fun ω ↦ exp3Prob (ι := ι) η t ω :=
      differentiable_softmax.continuous.measurable.comp (by fun_prop)
    refine Measurable.of_eval fun a ↦ ?_
    simp_rw [exp3Est_succ, importanceWeightedEstimate_def]
    refine (measurable_pi_apply a |>.comp ih).add (measurable_const.sub ?_)
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton a)
    · exact (measurable_const.sub (measurable_snd.comp (measurable_pi_apply t))).div
        ((measurable_pi_apply a).comp hp)

/-- The sampling probabilities of round `t` are a measurable function of the trajectory. -/
@[fun_prop]
theorem measurable_exp3Prob (η : ℝ) (t : ℕ) : Measurable (exp3Prob (ι := ι) η t) :=
  differentiable_softmax.continuous.measurable.comp (by fun_prop)

end Exp3

/-! ### The Exp3 policy -/

section Weights

variable [Fintype ι] [MeasurableSpace ι]

/-- The measure on the arms giving the mass `ENNReal.ofReal (p a)` to every arm `a`. -/
private def weightMeasure (p : ι → ℝ) : Measure ι :=
  ∑ a, ENNReal.ofReal (p a) • Measure.dirac a

private theorem weightMeasure_singleton [MeasurableSingletonClass ι] (p : ι → ℝ) (a : ι) :
    weightMeasure p {a} = ENNReal.ofReal (p a) := by
  classical
  simp [weightMeasure, Set.indicator_apply]

private theorem isProbabilityMeasure_weightMeasure {p : ι → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) : IsProbabilityMeasure (weightMeasure p) := by
  refine ⟨?_⟩
  simp only [weightMeasure, _root_.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp a, hsum, ENNReal.ofReal_one]

private theorem measurable_weightMeasure {α : Type*} [MeasurableSpace α] {p : α → ι → ℝ}
    (hp : ∀ a, Measurable fun x ↦ p x a) : Measurable fun x ↦ weightMeasure (p x) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp only [weightMeasure, _root_.sum_apply, smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun a _ ↦ (ENNReal.measurable_ofReal.comp (hp a)).mul_const _

end Weights

section Policy

variable [DecidableEq ι] [Fintype ι] [MeasurableSpace ι]

/-- The policy `π` is the Exp3 policy with learning rate `η`: it plays every arm with probability
`1 / K` in round `0`, and the arm `a` with probability `exp3Prob η (n + 1) ω a` after the history
through round `n` of `ω`. -/
def IsExp3 (η : ℝ) (π : Policy ι) : Prop :=
  (∀ a, π.first {a} = (Fintype.card ι : ℝ≥0∞)⁻¹) ∧
    ∀ n ω a, π.next n (frestrictLe n ω) {a} = ENNReal.ofReal (exp3Prob η (n + 1) ω a)

variable {η : ℝ} {π : Policy ι}

/-- Unfolding `TauCeti.Bandit.IsExp3`. -/
theorem isExp3_iff :
    IsExp3 η π ↔ (∀ a, π.first {a} = (Fintype.card ι : ℝ≥0∞)⁻¹) ∧
      ∀ n ω a, π.next n (frestrictLe n ω) {a} = ENNReal.ofReal (exp3Prob η (n + 1) ω a) :=
  Iff.rfl

/-- The Exp3 policy plays the arm `a` in round `0` with probability `exp3Prob η 0 ω a`, for every
trajectory `ω`. -/
theorem IsExp3.first_singleton (hπ : IsExp3 η π) (ω : ℕ → ι × ℝ) (a : ι) :
    π.first {a} = ENNReal.ofReal (exp3Prob η 0 ω a) := by
  have : Nonempty ι := nonempty_of_isProbabilityMeasure π.first
  rw [hπ.1, exp3Prob_zero, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos),
    ENNReal.ofReal_natCast]

/-- Two Exp3 policies with the same learning rate are equal. -/
theorem IsExp3.unique {π' : Policy ι} (hπ : IsExp3 η π) (hπ' : IsExp3 η π') : π = π' := by
  refine Policy.ext (Measure.ext_of_singleton fun a ↦ by rw [hπ.1, hπ'.1]) fun n ↦ ?_
  ext1 h
  let ω₀ : ℕ → ι × ℝ := fun _ ↦ h ⟨0, mem_Iic.2 n.zero_le⟩
  rw [← frestrictLe_updateFinset ω₀ h]
  exact Measure.ext_of_singleton fun a ↦ by rw [hπ.2, hπ'.2]

variable [MeasurableSingletonClass ι]

/-- A trajectory used to complete finite histories; the Exp3 probabilities after a history do not
depend on the completion. -/
private def baseTrajectory [Nonempty ι] : ℕ → ι × ℝ := fun _ ↦ (Classical.arbitrary ι, 0)

/-- The Exp3 policy with learning rate `η`: it plays the arm `a` with probability
`exp3Prob η t ω a` in round `t`. -/
def exp3Policy [Nonempty ι] (η : ℝ) : Policy ι where
  first := weightMeasure (exp3Prob η 0 baseTrajectory)
  next n :=
    { toFun h := weightMeasure (exp3Prob η (n + 1) (Function.updateFinset baseTrajectory (Iic n) h))
      measurable' := measurable_weightMeasure fun a ↦
        ((measurable_pi_apply a).comp (measurable_exp3Prob η (n + 1))).comp
          measurable_updateFinset }
  isProbabilityMeasure_first :=
    isProbabilityMeasure_weightMeasure (fun _ ↦ exp3Prob_pos.le) sum_exp3Prob
  isMarkovKernel_next _ :=
    ⟨fun _ ↦ isProbabilityMeasure_weightMeasure (fun _ ↦ exp3Prob_pos.le) sum_exp3Prob⟩

/-- `TauCeti.Bandit.exp3Policy η` is the Exp3 policy with learning rate `η`. -/
theorem isExp3_exp3Policy [Nonempty ι] (η : ℝ) : IsExp3 η (exp3Policy (ι := ι) η) := by
  refine ⟨fun a ↦ ?_, fun n ω a ↦ ?_⟩
  · simp only [exp3Policy, weightMeasure_singleton, exp3Prob_zero]
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
  · have h : exp3Prob η (n + 1) (Function.updateFinset baseTrajectory (Iic n) (frestrictLe n ω)) =
        exp3Prob η (n + 1) ω := dependsOn_exp3Prob η (n + 1) fun i hi ↦ by
      have hi' : i ≤ n := Nat.le_of_lt_succ hi
      simp [Function.updateFinset, hi']
    simp only [exp3Policy, Kernel.coe_mk, weightMeasure_singleton, h]

/-- For every learning rate there is exactly one Exp3 policy. -/
theorem isExp3_iff_eq_exp3Policy [Nonempty ι] : IsExp3 η π ↔ π = exp3Policy η :=
  ⟨fun h ↦ h.unique (isExp3_exp3Policy η), fun h ↦ h ▸ isExp3_exp3Policy η⟩

end Policy

/-! ### Unbiasedness under the law of the interaction -/

section Law

variable [DecidableEq ι] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {η : ℝ} {π : Policy ι} (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]

/-- Under the Exp3 policy, the arm of round `t` is drawn from `exp3Prob η t ω` given the earlier
rounds, and its reward from the environment at that arm: a nonnegative function of the rounds
before `t` and of the arm and reward of round `t` integrates as the `exp3Prob η t ω`-average over
the arms `b` of its integral for the reward law `ρ t b`. -/
theorem IsExp3.lintegral_envLaw (hπ : IsExp3 η π) (t : ℕ) {f : (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hdep : ∀ p, DependsOn (fun ω ↦ f ω p) (Set.Iio t)) :
    ∫⁻ ω, f ω (ω t) ∂envLaw ρ π =
      ∫⁻ ω, ∑ b, ENNReal.ofReal (exp3Prob η t ω b) * ∫⁻ x, f ω (b, x) ∂ρ t b ∂envLaw ρ π := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (envLaw ρ π)
  cases t with
  | zero =>
    have h (ω : ℕ → ι × ℝ) (p : ι × ℝ) : f ω p = f ω₀ p := hdep p (by simp)
    have hp (ω : ℕ → ι × ℝ) : exp3Prob η 0 ω = exp3Prob η 0 ω₀ :=
      dependsOn_exp3Prob η 0 (by simp)
    simp only [h, hp]
    rw [lintegral_envLaw_zero ρ π hf.of_uncurry_left, lintegral_fintype, lintegral_const,
      measure_univ, mul_one]
    simp_rw [hπ.first_singleton ω₀, mul_comm]
  | succ n =>
    -- Complete each history through round `n` by `ω₀`; predictability makes this irrelevant.
    let F : ((_ : Iic n) → ι × ℝ) → ι × ℝ → ℝ≥0∞ := fun h p ↦
      f (Function.updateFinset ω₀ (Iic n) h) p
    have hF : Measurable (Function.uncurry F) :=
      hf.comp ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd)
    have heq (ω : ℕ → ι × ℝ) (p : ι × ℝ) : f ω p = F (frestrictLe n ω) p :=
      hdep p fun i hi ↦ by
        have hi' : i ≤ n := Nat.le_of_lt_succ hi
        simp [Function.updateFinset, hi']
    simp_rw [heq]
    rw [lintegral_envLaw_succ ρ π n hF]
    refine lintegral_congr fun ω ↦ ?_
    rw [lintegral_fintype]
    simp_rw [hπ.2 n ω, mul_comm]

/-- **Importance weighting.** Under the Exp3 policy, a nonnegative function `φ` of the reward of
round `t`, on the event that round `t` plays the arm `a` and divided by the probability of that
arm, has the expectation `∫⁻ x, φ x ∂ρ t a`. -/
theorem IsExp3.lintegral_ite_arm_mul (hπ : IsExp3 η π) (t : ℕ) (a : ι) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ω, (if (ω t).1 = a then ENNReal.ofReal (exp3Prob η t ω a)⁻¹ * φ (ω t).2 else 0)
      ∂envLaw ρ π = ∫⁻ x, φ x ∂ρ t a := by
  have hf : Measurable (Function.uncurry fun (ω : ℕ → ι × ℝ) (p : ι × ℝ) ↦
      if p.1 = a then ENNReal.ofReal (exp3Prob η t ω a)⁻¹ * φ p.2 else 0) := by
    refine Measurable.ite (measurable_snd.fst (measurableSet_singleton a)) ?_ measurable_const
    exact (ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply a).comp (measurable_exp3Prob η t)).inv.comp measurable_fst)).mul
        (hφ.comp measurable_snd.snd)
  rw [hπ.lintegral_envLaw ρ t hf fun p ω ω' h ↦ by simp only [dependsOn_exp3Prob η t h]]
  have hconst (ω : ℕ → ι × ℝ) :
      ∑ b, ENNReal.ofReal (exp3Prob η t ω b) *
        ∫⁻ x, (if b = a then ENNReal.ofReal (exp3Prob η t ω a)⁻¹ * φ x else 0) ∂ρ t b =
      ∫⁻ x, φ x ∂ρ t a := by
    rw [sum_eq_single_of_mem a (mem_univ a) fun b _ hb ↦ by simp [hb]]
    simp only [↓reduceIte]
    rw [lintegral_const_mul _ hφ, ← mul_assoc, ← ENNReal.ofReal_mul exp3Prob_pos.le,
      mul_inv_cancel₀ exp3Prob_pos.ne', ENNReal.ofReal_one, one_mul]
  simp_rw [hconst]
  rw [lintegral_const, measure_univ, mul_one]

/-- The importance weight of the arm `a` in round `t`: the inverse of its probability under Exp3 on
the event that round `t` plays `a`, and `0` otherwise. -/
private def importanceWeight (η : ℝ) (t : ℕ) (a : ι) (ω : ℕ → ι × ℝ) : ℝ≥0∞ :=
  if (ω t).1 = a then ENNReal.ofReal (exp3Prob η t ω a)⁻¹ else 0

omit [∀ t, IsMarkovKernel (ρ t)] in
private theorem measurable_importanceWeight (η : ℝ) (t : ℕ) (a : ι) :
    Measurable (importanceWeight (ι := ι) η t a) :=
  Measurable.ite ((measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton a))
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply a).comp (measurable_exp3Prob η t)).inv)
    measurable_const

/-- Reweighting the law of the interaction with the Exp3 policy by the importance weight of the arm
`a` in round `t` makes the reward of round `t` have the law `ρ t a`. -/
private theorem IsExp3.map_withDensity_envLaw (hπ : IsExp3 η π) (t : ℕ) (a : ι) :
    ((envLaw ρ π).withDensity (importanceWeight η t a)).map (fun ω ↦ (ω t).2) = ρ t a := by
  ext s hs
  have hX : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).2 := measurable_snd.comp (measurable_pi_apply t)
  rw [Measure.map_apply hX hs, withDensity_apply _ (hX hs), ← lintegral_indicator (hX hs),
    ← lintegral_indicator_one hs, ← hπ.lintegral_ite_arm_mul ρ t a (measurable_one.indicator hs)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases h : (ω t).1 = a <;> by_cases hω : (ω t).2 ∈ s <;>
    simp [importanceWeight, Set.indicator, h, hω]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [∀ t, IsMarkovKernel (ρ t)] in
private theorem toReal_importanceWeight_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℕ) (a : ι) (ω : ℕ → ι × ℝ) :
    (importanceWeight η t a ω).toReal • f (ω t).2 =
      if (ω t).1 = a then (exp3Prob η t ω a)⁻¹ • f (ω t).2 else 0 := by
  by_cases h : (ω t).1 = a <;>
    simp [importanceWeight, h, ENNReal.toReal_ofReal (inv_nonneg.2 exp3Prob_pos.le)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under the Exp3 policy, if `f` is integrable for the reward law `ρ t a`, then `f` of the reward
of round `t`, on the event that round `t` plays the arm `a` and divided by the probability of that
arm, is integrable. -/
theorem IsExp3.integrable_ite_arm_smul (hπ : IsExp3 η π) {t : ℕ} {a : ι} {f : ℝ → E}
    (hf : Integrable f (ρ t a)) :
    Integrable (fun ω ↦ if (ω t).1 = a then (exp3Prob η t ω a)⁻¹ • f (ω t).2 else 0)
      (envLaw ρ π) := by
  rw [← hπ.map_withDensity_envLaw ρ t a] at hf
  have h := (integrable_map_measure hf.aestronglyMeasurable
    (measurable_snd.comp (measurable_pi_apply t)).aemeasurable).1 hf
  rw [integrable_withDensity_iff_integrable_smul' (measurable_importanceWeight η t a)
    (ae_of_all _ fun ω ↦ by unfold importanceWeight; split_ifs <;> simp)] at h
  simpa only [Function.comp_apply, toReal_importanceWeight_smul] using h

/-- **Unbiasedness of importance weighting.** Under the Exp3 policy, `f` of the reward of round
`t`, on the event that round `t` plays the arm `a` and divided by the probability of that arm, has
the expectation `∫ x, f x ∂ρ t a`. -/
theorem IsExp3.integral_ite_arm_smul (hπ : IsExp3 η π) {t : ℕ} {a : ι} {f : ℝ → E}
    (hf : AEStronglyMeasurable f (ρ t a)) :
    ∫ ω, (if (ω t).1 = a then (exp3Prob η t ω a)⁻¹ • f (ω t).2 else 0) ∂envLaw ρ π =
      ∫ x, f x ∂ρ t a := by
  rw [← hπ.map_withDensity_envLaw ρ t a] at hf ⊢
  have hX : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).2 := measurable_snd.comp (measurable_pi_apply t)
  rw [integral_map hX.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul
    (measurable_importanceWeight η t a)
    (ae_of_all _ fun ω ↦ by unfold importanceWeight; split_ifs <;> simp)]
  simp_rw [toReal_importanceWeight_smul]

/-- Under the Exp3 policy, the importance-weighted estimate of the arm `a` in round `t` is
integrable if the reward law `ρ t a` has a finite mean. -/
theorem IsExp3.integrable_importanceWeightedEstimate (hπ : IsExp3 η π) {t : ℕ} {a : ι}
    (hρ : Integrable (fun x ↦ x) (ρ t a)) :
    Integrable (fun ω ↦ importanceWeightedEstimate (exp3Prob η t ω) a (ω t).1 (ω t).2)
      (envLaw ρ π) := by
  simp_rw [importanceWeightedEstimate_eq_one_sub_ite]
  exact (integrable_const 1).sub
    (hπ.integrable_ite_arm_smul ρ (f := fun x ↦ 1 - x) ((integrable_const 1).sub hρ))

/-- **Unbiasedness of the Exp3 estimate.** Under the Exp3 policy, the importance-weighted estimate
of the arm `a` in round `t` has the expectation of the reward law `ρ t a`. -/
theorem IsExp3.integral_importanceWeightedEstimate (hπ : IsExp3 η π) {t : ℕ} {a : ι}
    (hρ : Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, importanceWeightedEstimate (exp3Prob η t ω) a (ω t).1 (ω t).2 ∂envLaw ρ π =
      ∫ x, x ∂ρ t a := by
  simp_rw [importanceWeightedEstimate_eq_one_sub_ite]
  rw [integral_sub (integrable_const 1) (hπ.integrable_ite_arm_smul ρ (f := fun x ↦ 1 - x)
    ((integrable_const 1).sub hρ)), hπ.integral_ite_arm_smul ρ (by fun_prop),
    integral_sub (integrable_const 1) hρ]
  simp

/-- Under the Exp3 policy, the increment of the estimate of the arm `a` in round `t` has the
expectation of the reward law `ρ t a`. -/
theorem IsExp3.integral_exp3Est_succ_sub (hπ : IsExp3 η π) {t : ℕ} {a : ι}
    (hρ : Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, (exp3Est η (t + 1) ω a - exp3Est η t ω a) ∂envLaw ρ π = ∫ x, x ∂ρ t a := by
  simp_rw [exp3Est_succ, add_sub_cancel_left]
  exact hπ.integral_importanceWeightedEstimate ρ hρ

/-- Under the Exp3 policy, the estimate of the arm `a` before round `n` is integrable if the
reward laws of `a` in the rounds `t < n` have finite means. -/
theorem IsExp3.integrable_exp3Est (hπ : IsExp3 η π) {n : ℕ} {a : ι}
    (hρ : ∀ t < n, Integrable (fun x ↦ x) (ρ t a)) :
    Integrable (fun ω ↦ exp3Est η n ω a) (envLaw ρ π) := by
  simp_rw [exp3Est_eq_sum]
  exact integrable_finsetSum _ fun t ht ↦
    hπ.integrable_importanceWeightedEstimate ρ (hρ t (mem_range.1 ht))

/-- Under the Exp3 policy, the expected estimate of the arm `a` before round `n` is the sum of the
means of the reward laws of `a` in the rounds `t < n`. For an oblivious adversary, whose reward
laws are the point masses at a table `x t a`, it is `∑ t ∈ range n, x t a`. -/
theorem IsExp3.integral_exp3Est (hπ : IsExp3 η π) {n : ℕ} {a : ι}
    (hρ : ∀ t < n, Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, exp3Est η n ω a ∂envLaw ρ π = ∑ t ∈ range n, ∫ x, x ∂ρ t a := by
  simp_rw [exp3Est_eq_sum]
  rw [integral_finsetSum _ fun t ht ↦
    hπ.integrable_importanceWeightedEstimate ρ (hρ t (mem_range.1 ht))]
  exact sum_congr rfl fun t ht ↦ hπ.integral_importanceWeightedEstimate ρ (hρ t (mem_range.1 ht))

/-- Under the Exp3 policy, the expectation of the sum over the arms of `1` minus their
importance-weighted estimates in round `t` is `∑ a, (1 - ∫ x, x ∂ρ t a)`. For rewards in `[0, 1]`
it is at most the number of arms. -/
theorem IsExp3.integral_sum_one_sub_importanceWeightedEstimate (hπ : IsExp3 η π) {t : ℕ}
    (hρ : ∀ a, Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, ∑ a, (1 - importanceWeightedEstimate (exp3Prob η t ω) a (ω t).1 (ω t).2) ∂envLaw ρ π =
      ∑ a, (1 - ∫ x, x ∂ρ t a) := by
  rw [integral_finsetSum (f := fun a ω ↦
      1 - importanceWeightedEstimate (exp3Prob η t ω) a (ω t).1 (ω t).2) _ fun a _ ↦
    (integrable_const 1).sub (hπ.integrable_importanceWeightedEstimate ρ (hρ a))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [integral_sub (integrable_const 1) (hπ.integrable_importanceWeightedEstimate ρ (hρ a)),
    hπ.integral_importanceWeightedEstimate ρ (hρ a)]
  simp

end Law

end TauCeti.Bandit
