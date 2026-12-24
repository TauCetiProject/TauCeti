/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Policy
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# The importance-weighted estimator and the Exp3 policy

For a vector `p : ι → ℝ` of sampling probabilities, the loss-based importance-weighted estimate of
the reward of the arm `a`, after the arm `b` was played and gave the reward `x`, is
`1 - [b = a] (1 - x) / p a` (`TauCeti.Bandit.importanceWeightedEstimate`). When `p` is a
probability vector with `p a ≠ 0`, its average over `b ~ p` is the reward of `a`, whatever the
rewards of the other arms (`TauCeti.Bandit.sum_mul_importanceWeightedEstimate`), and it is at most
`1` when `x ≤ 1` and `0 ≤ p a`.

Exp3 with learning rate `η` keeps the sums `TauCeti.Bandit.exp3Est η t ω a` of these estimates over
the rounds before `t` and samples the arm of round `t` from their softmax
`TauCeti.Bandit.exp3Prob η t ω`. A policy is the Exp3 policy (`TauCeti.Bandit.IsExp3`) if it plays
the uniform law in round `0` and `exp3Prob η (n + 1) ω` after the history through round `n`; for
every `η` there is exactly one such policy (`TauCeti.Bandit.isExp3_iff_eq_exp3Policy`).

More generally, a policy samples from `p : ℕ → (ℕ → ι × ℝ) → ι → ℝ`
(`TauCeti.Bandit.Policy.SamplesFrom`) if it plays the arm of round `t` with the probabilities
`p t ω`; the Exp3 policy samples from `exp3Prob η` (`TauCeti.Bandit.IsExp3.samplesFrom`). The
importance-weighting identities below hold for every policy sampling from positive probabilities.

## Main statements

* `TauCeti.Bandit.dependsOn_exp3Est`, `TauCeti.Bandit.dependsOn_exp3Prob`: the estimates and the
  probabilities of round `t` are functions of the rounds before `t`.
* `TauCeti.Bandit.exp3Prob_pos`, `TauCeti.Bandit.sum_exp3Prob`: the sampling probabilities form a
  probability vector with no zero coordinate.
* `TauCeti.Bandit.Policy.SamplesFrom.lintegral_envLaw`: under a policy sampling from `p` and any
  environment, the arm of round `t` is drawn from `p t ω` given the earlier rounds.
* `TauCeti.Bandit.Policy.SamplesFrom.integral_ite_arm_smul`,
  `TauCeti.Bandit.Policy.SamplesFrom.integral_importanceWeightedEstimate`: importance weighting by
  positive sampling probabilities is unbiased.
* `TauCeti.Bandit.IsExp3.integral_exp3Est_succ_sub`, `TauCeti.Bandit.IsExp3.integral_exp3Est`:
  unbiasedness. If the reward law of the arm `a` in round `t` has a finite mean, the expected
  increment of the estimate of `a` in round `t` is that mean, so, when these means are finite for
  all rounds `t < n`, `E (exp3Est η n ω a)` is their sum. For an oblivious adversary, whose reward
  laws are the point masses at a reward table `x t a`, this is `∑ t < n, x t a`.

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
  simp [importanceWeightedEstimate_def, mul_sub, sum_sub_distrib, hsum, mul_div_cancel₀ _ hp]

/-- The `p`-weighted sum over the arms of `1` minus the estimates, after the arm `b` gave the
reward `x`, is `1 - x` when `p b ≠ 0`. -/
theorem sum_mul_one_sub_importanceWeightedEstimate (hp : p b ≠ 0) (x : ℝ) :
    ∑ a, p a * (1 - importanceWeightedEstimate p a b x) = 1 - x := by
  simp [importanceWeightedEstimate_def, mul_div_cancel₀ _ hp]

/-- If `p` has no zero coordinate, the `p`-weighted sum over the played arms `b` of the sum over
the arms of `1` minus the estimates, after the reward `y b` of the played arm `b`, is
`∑ a, (1 - y a)`. -/
theorem sum_mul_sum_one_sub_importanceWeightedEstimate (hp : ∀ a, p a ≠ 0) (y : ι → ℝ) :
    ∑ b, p b * ∑ a, (1 - importanceWeightedEstimate p a b (y b)) = ∑ a, (1 - y a) :=
  sum_congr rfl fun b _ ↦ by simp [importanceWeightedEstimate_def, mul_div_cancel₀ _ (hp b)]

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
theorem sum_exp3Prob : ∑ a, exp3Prob η t ω a = 1 := by
  have : Nonempty ι := ⟨(ω 0).1⟩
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
  first := uniformOn Set.univ
  next n :=
    { toFun h := Measure.sum fun a ↦ ENNReal.ofReal
        (exp3Prob η (n + 1) (Function.updateFinset baseTrajectory (Iic n) h) a) • Measure.dirac a
      measurable' := TauCeti.MeasureTheory.measurable_sum_smul_dirac fun a ↦
        ENNReal.measurable_ofReal.comp (((measurable_pi_apply a).comp
          (measurable_exp3Prob η (n + 1))).comp measurable_updateFinset) }
  isProbabilityMeasure_first := inferInstance
  isMarkovKernel_next _ := ⟨fun _ ↦ HasSum.isProbabilityMeasure_sum_dirac
    (fun _ ↦ exp3Prob_pos.le) (sum_exp3Prob (ι := ι) ▸ hasSum_fintype _)⟩

/-- `TauCeti.Bandit.exp3Policy η` is the Exp3 policy with learning rate `η`. -/
@[simp]
theorem isExp3_exp3Policy [Nonempty ι] (η : ℝ) : IsExp3 η (exp3Policy (ι := ι) η) := by
  refine ⟨fun a ↦ ?_, fun n ω a ↦ ?_⟩
  · simp [exp3Policy, uniformOn_univ, one_div]
  · have h : exp3Prob η (n + 1) (Function.updateFinset baseTrajectory (Iic n) (frestrictLe n ω)) =
        exp3Prob η (n + 1) ω := dependsOn_exp3Prob η (n + 1) fun i hi ↦ by
      have hi' : i ≤ n := Nat.le_of_lt_succ hi
      simp [Function.updateFinset, hi']
    simp only [exp3Policy, Kernel.coe_mk, Measure.sum_smul_dirac_singleton, h]

/-- In round `0`, the Exp3 policy plays every arm with probability `1 / K`. -/
@[simp]
theorem exp3Policy_first_singleton [Nonempty ι] (η : ℝ) (a : ι) :
    (exp3Policy η).first {a} = (Fintype.card ι : ℝ≥0∞)⁻¹ :=
  (isExp3_exp3Policy η).1 a

/-- After the history through round `n` of `ω`, the Exp3 policy plays the arm `a` with probability
`exp3Prob η (n + 1) ω a`. -/
@[simp]
theorem exp3Policy_next_singleton [Nonempty ι] (η : ℝ) (n : ℕ) (ω : ℕ → ι × ℝ) (a : ι) :
    (exp3Policy η).next n (frestrictLe n ω) {a} = ENNReal.ofReal (exp3Prob η (n + 1) ω a) :=
  (isExp3_exp3Policy η).2 n ω a

/-- For every learning rate there is exactly one Exp3 policy. -/
theorem isExp3_iff_eq_exp3Policy [Nonempty ι] : IsExp3 η π ↔ π = exp3Policy η :=
  ⟨fun h ↦ h.unique (isExp3_exp3Policy η), fun h ↦ h ▸ isExp3_exp3Policy η⟩

end Policy

/-! ### Importance weighting under a sampling policy -/

section Sampling

variable [MeasurableSpace ι]

/-- The policy `π` samples the arm of round `t` from the vector `p t ω`: it plays the arm `a`
with probability `p 0 ω a` in round `0`, for every trajectory `ω`, and with probability
`p (n + 1) ω a` after the history through round `n` of `ω`. -/
def Policy.SamplesFrom (π : Policy ι) (p : ℕ → (ℕ → ι × ℝ) → ι → ℝ) : Prop :=
  (∀ ω a, π.first {a} = ENNReal.ofReal (p 0 ω a)) ∧
    ∀ n ω a, π.next n (frestrictLe n ω) {a} = ENNReal.ofReal (p (n + 1) ω a)

variable {π : Policy ι} {p : ℕ → (ℕ → ι × ℝ) → ι → ℝ}

/-- Unfolding `TauCeti.Bandit.Policy.SamplesFrom`. -/
theorem Policy.samplesFrom_iff :
    π.SamplesFrom p ↔ (∀ ω a, π.first {a} = ENNReal.ofReal (p 0 ω a)) ∧
      ∀ n ω a, π.next n (frestrictLe n ω) {a} = ENNReal.ofReal (p (n + 1) ω a) :=
  Iff.rfl

/-- For a policy sampling from `p`, the probability `ENNReal.ofReal (p t ω a)` of the arm `a` in
round `t` depends only on the rounds before `t`. -/
theorem Policy.SamplesFrom.dependsOn_ofReal (hπ : π.SamplesFrom p) (t : ℕ) (a : ι) :
    DependsOn (fun ω ↦ ENNReal.ofReal (p t ω a)) (Set.Iio t) := by
  intro ω ω' h
  dsimp only
  cases t with
  | zero => rw [← hπ.1 ω a, ← hπ.1 ω' a]
  | succ n =>
    have hω : frestrictLe n ω = frestrictLe n ω' :=
      funext fun i ↦ h i (Set.mem_Iio.2 (Nat.lt_succ_of_le (mem_Iic.1 i.property)))
    rw [← hπ.2 n ω a, ← hπ.2 n ω' a, hω]

/-- For a policy sampling from `p`, the probability `ENNReal.ofReal (p t ω a)` of the arm `a` in
round `t` is a measurable function of the trajectory. -/
theorem Policy.SamplesFrom.measurable_ofReal [MeasurableSingletonClass ι]
    (hπ : π.SamplesFrom p) (t : ℕ) (a : ι) :
    Measurable fun ω ↦ ENNReal.ofReal (p t ω a) := by
  cases t with
  | zero =>
    simp_rw [← hπ.1 _ a]
    exact measurable_const
  | succ n =>
    simp_rw [← hπ.2 n _ a]
    exact ((π.next n).measurable_coe (measurableSet_singleton a)).comp (measurable_frestrictLe n)

variable [MeasurableSingletonClass ι] (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]

/-- For a policy sampling from `p`, the arm of round `t` is drawn from `p t ω` given the earlier
rounds, and its reward from the environment at that arm: a nonnegative function of the rounds
before `t` and of the arm and reward of round `t` integrates as the `p t ω`-average over the arms
`b` of its integral for the reward law `ρ t b`. -/
theorem Policy.SamplesFrom.lintegral_envLaw [Fintype ι] (hπ : π.SamplesFrom p) (t : ℕ)
    {f : (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hdep : ∀ q, DependsOn (fun ω ↦ f ω q) (Set.Iio t)) :
    ∫⁻ ω, f ω (ω t) ∂envLaw ρ π =
      ∫⁻ ω, ∑ b, ENNReal.ofReal (p t ω b) * ∫⁻ x, f ω (b, x) ∂ρ t b ∂envLaw ρ π := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (envLaw ρ π)
  cases t with
  | zero =>
    have h (ω : ℕ → ι × ℝ) (q : ι × ℝ) : f ω q = f ω₀ q := hdep q (by simp)
    simp only [h, ← hπ.1]
    rw [lintegral_envLaw_zero ρ π hf.of_uncurry_left, lintegral_fintype, lintegral_const,
      measure_univ, mul_one]
    simp_rw [mul_comm]
  | succ n =>
    rw [lintegral_envLaw_succ_of_dependsOn ρ π n hf hdep]
    refine lintegral_congr fun ω ↦ ?_
    rw [lintegral_fintype]
    simp_rw [hπ.2 n ω, mul_comm]

variable [DecidableEq ι]

/-- **Importance weighting.** For a policy sampling from `p` with `p t ω a > 0`, a nonnegative
function `φ` of the reward of round `t`, on the event that round `t` plays the arm `a` and divided
by the probability of that arm, has the expectation `∫⁻ x, φ x ∂ρ t a`. -/
theorem Policy.SamplesFrom.lintegral_ite_arm_mul (hπ : π.SamplesFrom p) {t : ℕ} {a : ι}
    (hp : ∀ ω, 0 < p t ω a) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, (if (ω t).1 = a then ENNReal.ofReal (p t ω a)⁻¹ * φ (ω t).2 else 0) ∂envLaw ρ π =
      ∫⁻ x, φ x ∂ρ t a := by
  -- For an arm law `μ` charging `a`, the arm average of the weighted reward integral is the
  -- reward integral at `a`.
  have hstep (μ : Measure ι) [IsFiniteMeasure μ] (hμ : μ {a} ≠ 0) :
      ∫⁻ b, ∫⁻ x, (if b = a then (μ {a})⁻¹ * φ x else 0) ∂ρ t b ∂μ = ∫⁻ x, φ x ∂ρ t a := by
    have h : (fun b ↦ ∫⁻ x, (if b = a then (μ {a})⁻¹ * φ x else 0) ∂ρ t b) =
        Set.indicator {a} fun _ ↦ (μ {a})⁻¹ * ∫⁻ x, φ x ∂ρ t a := by
      ext b
      by_cases hb : b = a
      · subst hb
        simp [lintegral_const_mul _ hφ]
      · simp [hb]
    rw [h, lintegral_indicator_const (measurableSet_singleton a), mul_right_comm,
      ENNReal.inv_mul_cancel hμ (measure_ne_top μ _), one_mul]
  have hinv (ω : ℕ → ι × ℝ) : ENNReal.ofReal (p t ω a)⁻¹ = (ENNReal.ofReal (p t ω a))⁻¹ :=
    ENNReal.ofReal_inv_of_pos (hp ω)
  simp_rw [hinv]
  cases t with
  | zero =>
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (envLaw ρ π)
    simp_rw [← hπ.1 _ a]
    exact (lintegral_envLaw_zero ρ π
      (f := fun q ↦ if q.1 = a then (π.first {a})⁻¹ * φ q.2 else 0)
      (Measurable.ite (measurable_fst (measurableSet_singleton a))
        (measurable_const.mul (hφ.comp measurable_snd)) measurable_const)).trans
      (hstep π.first (by rw [hπ.1 ω₀ a]; exact (ENNReal.ofReal_pos.2 (hp ω₀)).ne'))
  | succ n =>
    simp_rw [← hπ.2 n _ a]
    refine (lintegral_envLaw_succ ρ π n
      (f := fun h q ↦ if q.1 = a then (π.next n h {a})⁻¹ * φ q.2 else 0)
      (Measurable.ite (measurable_snd.fst (measurableSet_singleton a))
        ((((π.next n).measurable_coe (measurableSet_singleton a)).comp measurable_fst).inv.mul
          (hφ.comp measurable_snd.snd)) measurable_const)).trans ?_
    refine (lintegral_congr fun ω ↦ hstep _ ?_).trans ?_
    · rw [hπ.2 n ω a]
      exact (ENNReal.ofReal_pos.2 (hp ω)).ne'
    · rw [lintegral_const, measure_univ, mul_one]

/-- The importance weight of the arm `a` in round `t` for the sampling probabilities `p`: the
inverse of the probability of `a` on the event that round `t` plays `a`, and `0` otherwise. -/
private def importanceWeight (p : ℕ → (ℕ → ι × ℝ) → ι → ℝ) (t : ℕ) (a : ι)
    (ω : ℕ → ι × ℝ) : ℝ≥0∞ :=
  if (ω t).1 = a then ENNReal.ofReal (p t ω a)⁻¹ else 0

private theorem Policy.SamplesFrom.measurable_importanceWeight (hπ : π.SamplesFrom p) {t : ℕ}
    {a : ι} (hp : ∀ ω, 0 < p t ω a) : Measurable (importanceWeight p t a) := by
  have h : importanceWeight p t a =
      fun ω ↦ if (ω t).1 = a then (ENNReal.ofReal (p t ω a))⁻¹ else 0 :=
    funext fun ω ↦ by simp only [importanceWeight, ENNReal.ofReal_inv_of_pos (hp ω)]
  rw [h]
  exact Measurable.ite ((measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton a))
    (hπ.measurable_ofReal t a).inv measurable_const

/-- Reweighting the law of the interaction with a policy sampling from `p` by the importance weight
of the arm `a` in round `t` makes the reward of round `t` have the law `ρ t a`. -/
private theorem Policy.SamplesFrom.map_withDensity_envLaw (hπ : π.SamplesFrom p) {t : ℕ} {a : ι}
    (hp : ∀ ω, 0 < p t ω a) :
    ((envLaw ρ π).withDensity (importanceWeight p t a)).map (fun ω ↦ (ω t).2) = ρ t a := by
  have hX : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).2 := measurable_snd.comp (measurable_pi_apply t)
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [lintegral_map hφ hX, lintegral_withDensity_eq_lintegral_mul _
    (hπ.measurable_importanceWeight hp) (g := fun ω ↦ φ (ω t).2) (hφ.comp hX),
    ← hπ.lintegral_ite_arm_mul ρ hp hφ]
  simp only [importanceWeight, Pi.mul_apply, ite_zero_mul]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem toReal_importanceWeight_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ} {a : ι} (hp : ∀ ω, 0 < p t ω a) (f : ℝ → E) (ω : ℕ → ι × ℝ) :
    (importanceWeight p t a ω).toReal • f (ω t).2 =
      if (ω t).1 = a then (p t ω a)⁻¹ • f (ω t).2 else 0 := by
  by_cases h : (ω t).1 = a <;>
    simp [importanceWeight, h, ENNReal.toReal_ofReal (inv_nonneg.2 (hp ω).le)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a policy sampling from `p` with `p t ω a > 0`, if `f` is integrable for the reward law
`ρ t a`, then `f` of the reward of round `t`, on the event that round `t` plays the arm `a` and
divided by the probability of that arm, is integrable. -/
theorem Policy.SamplesFrom.integrable_ite_arm_smul (hπ : π.SamplesFrom p) {t : ℕ} {a : ι}
    (hp : ∀ ω, 0 < p t ω a) {f : ℝ → E} (hf : Integrable f (ρ t a)) :
    Integrable (fun ω ↦ if (ω t).1 = a then (p t ω a)⁻¹ • f (ω t).2 else 0) (envLaw ρ π) := by
  rw [← hπ.map_withDensity_envLaw ρ hp] at hf
  have h := (integrable_map_measure hf.aestronglyMeasurable
    (measurable_snd.comp (measurable_pi_apply t)).aemeasurable).1 hf
  rw [integrable_withDensity_iff_integrable_smul' (hπ.measurable_importanceWeight hp)
    (ae_of_all _ fun ω ↦ by unfold importanceWeight; split_ifs <;> simp)] at h
  simpa only [Function.comp_apply, toReal_importanceWeight_smul hp] using h

/-- **Unbiasedness of importance weighting.** For a policy sampling from `p` with `p t ω a > 0`, the
Bochner integral of `f` of the reward of round `t`, on the event that round `t` plays the arm `a`
and divided by the probability of that arm, equals `∫ x, f x ∂ρ t a`. When `f` is integrable for
`ρ t a`, so that the left side is integrable
(`TauCeti.Bandit.Policy.SamplesFrom.integrable_ite_arm_smul`), and `E` is complete, this says that
this importance-weighted quantity has the expectation `∫ x, f x ∂ρ t a`. -/
theorem Policy.SamplesFrom.integral_ite_arm_smul (hπ : π.SamplesFrom p) {t : ℕ} {a : ι}
    (hp : ∀ ω, 0 < p t ω a) {f : ℝ → E} (hf : AEStronglyMeasurable f (ρ t a)) :
    ∫ ω, (if (ω t).1 = a then (p t ω a)⁻¹ • f (ω t).2 else 0) ∂envLaw ρ π =
      ∫ x, f x ∂ρ t a := by
  rw [← hπ.map_withDensity_envLaw ρ hp] at hf ⊢
  have hX : Measurable fun ω : ℕ → ι × ℝ ↦ (ω t).2 := measurable_snd.comp (measurable_pi_apply t)
  rw [integral_map hX.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul (hπ.measurable_importanceWeight hp)
    (ae_of_all _ fun ω ↦ by unfold importanceWeight; split_ifs <;> simp)]
  simp_rw [toReal_importanceWeight_smul hp]

/-- For a policy sampling from `p` with `p t ω a > 0`, the importance-weighted estimate of the arm
`a` in round `t` for the probabilities `p t ω` is integrable if the reward law `ρ t a` has a finite
mean. -/
theorem Policy.SamplesFrom.integrable_importanceWeightedEstimate (hπ : π.SamplesFrom p) {t : ℕ}
    {a : ι} (hp : ∀ ω, 0 < p t ω a) (hρ : Integrable (fun x ↦ x) (ρ t a)) :
    Integrable (fun ω ↦ importanceWeightedEstimate (p t ω) a (ω t).1 (ω t).2) (envLaw ρ π) := by
  simp_rw [importanceWeightedEstimate_eq_one_sub_ite]
  exact (integrable_const 1).sub
    (hπ.integrable_ite_arm_smul ρ hp (f := fun x ↦ 1 - x) ((integrable_const 1).sub hρ))

/-- **Unbiasedness of the importance-weighted estimate.** For a policy sampling from `p` with
`p t ω a > 0`, the importance-weighted estimate of the arm `a` in round `t` for the probabilities
`p t ω` has the expectation of the reward law `ρ t a`. -/
theorem Policy.SamplesFrom.integral_importanceWeightedEstimate (hπ : π.SamplesFrom p) {t : ℕ}
    {a : ι} (hp : ∀ ω, 0 < p t ω a) (hρ : Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, importanceWeightedEstimate (p t ω) a (ω t).1 (ω t).2 ∂envLaw ρ π = ∫ x, x ∂ρ t a := by
  simp_rw [importanceWeightedEstimate_eq_one_sub_ite]
  rw [integral_sub (integrable_const 1) (hπ.integrable_ite_arm_smul ρ hp (f := fun x ↦ 1 - x)
    ((integrable_const 1).sub hρ)), hπ.integral_ite_arm_smul ρ hp (by fun_prop),
    integral_sub (integrable_const 1) hρ]
  simp

/-- For a policy sampling from `p` with positive probabilities in round `t`, the expectation of the
sum over the arms of `1` minus their importance-weighted estimates in round `t` is
`∑ a, (1 - ∫ x, x ∂ρ t a)`. For rewards in `[0, 1]` it is at most the number of arms. -/
theorem Policy.SamplesFrom.integral_sum_one_sub_importanceWeightedEstimate [Fintype ι]
    (hπ : π.SamplesFrom p) {t : ℕ} (hp : ∀ ω a, 0 < p t ω a)
    (hρ : ∀ a, Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, ∑ a, (1 - importanceWeightedEstimate (p t ω) a (ω t).1 (ω t).2) ∂envLaw ρ π =
      ∑ a, (1 - ∫ x, x ∂ρ t a) := by
  rw [integral_finsetSum (f := fun a ω ↦
      1 - importanceWeightedEstimate (p t ω) a (ω t).1 (ω t).2) _ fun a _ ↦
    (integrable_const 1).sub
      (hπ.integrable_importanceWeightedEstimate ρ (fun ω ↦ hp ω a) (hρ a))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [integral_sub (integrable_const 1)
      (hπ.integrable_importanceWeightedEstimate ρ (fun ω ↦ hp ω a) (hρ a)),
    hπ.integral_importanceWeightedEstimate ρ (fun ω ↦ hp ω a) (hρ a)]
  simp

end Sampling

/-! ### Unbiasedness of the Exp3 estimates -/

section Law

variable [DecidableEq ι] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {η : ℝ} {π : Policy ι} (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]

omit [MeasurableSingletonClass ι] in
/-- The Exp3 policy samples the arm of round `t` from `exp3Prob η t ω`. -/
theorem IsExp3.samplesFrom (hπ : IsExp3 η π) : π.SamplesFrom (exp3Prob η) :=
  ⟨hπ.first_singleton, hπ.2⟩

/-- Under the Exp3 policy, the increment of the estimate of the arm `a` in round `t` has the
expectation of the reward law `ρ t a`. -/
theorem IsExp3.integral_exp3Est_succ_sub (hπ : IsExp3 η π) {t : ℕ} {a : ι}
    (hρ : Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, (exp3Est η (t + 1) ω a - exp3Est η t ω a) ∂envLaw ρ π = ∫ x, x ∂ρ t a := by
  simp_rw [exp3Est_succ, add_sub_cancel_left]
  exact hπ.samplesFrom.integral_importanceWeightedEstimate ρ (fun _ ↦ exp3Prob_pos) hρ

/-- Under the Exp3 policy, the estimate of the arm `a` before round `n` is integrable if the
reward laws of `a` in the rounds `t < n` have finite means. -/
theorem IsExp3.integrable_exp3Est (hπ : IsExp3 η π) {n : ℕ} {a : ι}
    (hρ : ∀ t < n, Integrable (fun x ↦ x) (ρ t a)) :
    Integrable (fun ω ↦ exp3Est η n ω a) (envLaw ρ π) := by
  simp_rw [exp3Est_eq_sum]
  exact integrable_finsetSum _ fun t ht ↦ hπ.samplesFrom.integrable_importanceWeightedEstimate ρ
    (fun _ ↦ exp3Prob_pos) (hρ t (mem_range.1 ht))

/-- Under the Exp3 policy, the expected estimate of the arm `a` before round `n` is the sum of the
means of the reward laws of `a` in the rounds `t < n`. For an oblivious adversary, whose reward
laws are the point masses at a table `x t a`, it is `∑ t ∈ range n, x t a`. -/
theorem IsExp3.integral_exp3Est (hπ : IsExp3 η π) {n : ℕ} {a : ι}
    (hρ : ∀ t < n, Integrable (fun x ↦ x) (ρ t a)) :
    ∫ ω, exp3Est η n ω a ∂envLaw ρ π = ∑ t ∈ range n, ∫ x, x ∂ρ t a := by
  simp_rw [exp3Est_eq_sum]
  rw [integral_finsetSum _ fun t ht ↦ hπ.samplesFrom.integrable_importanceWeightedEstimate ρ
    (fun _ ↦ exp3Prob_pos) (hρ t (mem_range.1 ht))]
  exact sum_congr rfl fun t ht ↦ hπ.samplesFrom.integral_importanceWeightedEstimate ρ
    (fun _ ↦ exp3Prob_pos) (hρ t (mem_range.1 ht))

end Law

end TauCeti.Bandit
