/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Bandit.PrefixSum
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Exact moment generating functions of adaptively weighted bandit noises

This file computes exactly the moment generating functions of two adaptively weighted noises in a
two-armed bandit and compares them with the sub-Gaussian bounds of
`hasSubgaussianMGF_weightedNoise`.
Two arms have the means `0.3` and `-0.2`, and every reward is its arm's mean plus or minus
`σ = √c`, each with probability `1/2`, where `c = 0.7`. The policy plays arm `0` in round `0`,
repeats an arm after a positive reward and switches to the other arm otherwise; with these
numbers a reward is positive exactly when it is the mean plus `σ`.

For any weight `w a k` depending on the arm `a` played and on the pull counts `k` of the two arms
before the round, the moment generating function of the weighted noise
`∑_{t<n} w A_t k_t (X_t - mean A_t)` is the value `value w θ n 0 (0, 0)` of a backward recursion
over the two signs of the reward (`mgf_weightedNoise`). Two choices of weight give the
centred sum `S` of the first two rewards of arm `0`, which is `prefixNoise ν 0 2`, and the
difference `S'` of these sums for the arms `0` and `1`. Over six rounds their moment generating
functions are explicit: `E exp S = 1.8743`, `E exp (-S) = 1.8526` and `E exp S' = 2.9612`. The
first and the last lie below the bounds `exp 0.7 = 2.0138` and `exp 1.4 = 4.0552` that
`hasSubgaussianMGF_prefixNoise` and `hasSubgaussianMGF_prefixNoise_sub` give, through
`hasSubgaussianMGF_weightedNoise` with sums of squared weights at most `2` and `4`, although the
policy decides adaptively which rounds carry a weight.

## Main statements

* `mgf_weightedNoise`: the moment generating function of a weighted noise whose weight reads the
  arm and the pull counts is given by the recursion `value`.
* `mgf_prefixNoise_six`, `mgf_prefixNoise_sub_six`: the closed forms over six rounds, in
  `exp (θ σ)`.
* `mgf_prefixNoise_six_one_le`, `mgf_prefixNoise_sub_six_one_le`: the bounds of
  `hasSubgaussianMGF_prefixNoise` and `hasSubgaussianMGF_prefixNoise_sub` at `θ = 1`.
* `abs_mgf_prefixNoise_six_one_sub_lt`, `abs_mgf_prefixNoise_six_neg_one_sub_lt`,
  `abs_mgf_prefixNoise_sub_six_one_sub_lt`: the three values to four decimals.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Lemma 20.2, the supermartingale
  behind `hasSubgaussianMGF_weightedNoise`.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open Real (exp exp_pos)
open scoped ENNReal NNReal

namespace TauCeti.Examples.BanditSignedRewards

open TauCeti.Bandit TauCeti.Probability

/-- The variance proxy `c = 0.7` of the rewards. -/
def c : ℝ≥0 := 7 / 10

/-- The variance proxy is `0.7`. -/
theorem coe_c : (c : ℝ) = 7 / 10 := by
  norm_num [c]

/-- The distance `σ = √c` of each reward from its arm's mean. -/
def σ : ℝ := NNReal.sqrt c

/-- The distance `σ` is positive. -/
theorem σ_pos : 0 < σ := by
  simp [σ, c]

/-- `σ² = 0.7`. -/
theorem σ_sq : σ ^ 2 = 7 / 10 := by
  rw [σ, ← NNReal.coe_pow, NNReal.sq_sqrt, c]
  norm_num

/-- The means `0.3` and `-0.2` of the two arms. -/
def means : Fin 2 → ℝ := ![3 / 10, -1 / 5]

/-- The mean of arm `0` is `0.3`. -/
@[simp]
theorem means_zero : means 0 = 3 / 10 := by
  simp [means]

/-- The mean of arm `1` is `-0.2`. -/
@[simp]
theorem means_one : means 1 = -1 / 5 := by
  simp [means]

/-- Every arm has a mean of absolute value less than `σ`, so its reward is positive exactly when
it is the mean plus `σ`. -/
theorem abs_means_lt (a : Fin 2) : |means a| < σ := by
  have h : (3 / 10 : ℝ) < σ := by
    nlinarith [σ_sq, σ_pos]
  fin_cases a <;> simp [means, abs_of_pos] <;> linarith

/-- The bandit: arm `a` pays `means a ± σ`, each with probability `1/2`. -/
def ν (a : Fin 2) : ProbabilityMeasure ℝ :=
  ⟨bernoulliMeasure (means a + σ) (means a - σ) unitInterval.half, inferInstance⟩

/-- The law of arm `a` is the two-point law at `means a + σ` and `means a - σ`, each with
probability `1/2`. -/
@[simp]
theorem coe_ν (a : Fin 2) :
    (ν a : Measure ℝ) = bernoulliMeasure (means a + σ) (means a - σ) unitInterval.half := (rfl)

/-- The mean of arm `a` is `means a`. -/
@[simp]
theorem mean_ν (a : Fin 2) : mean ν a = means a := by
  rw [mean_def, coe_ν, integral_bernoulliMeasure, unitInterval.coe_half]
  simp only [smul_eq_mul]
  ring

/-- Every arm has a `c`-sub-Gaussian centred law, by Hoeffding's lemma: its rewards lie in an
interval of length `2 σ`. -/
theorem hasSubgaussianMGF_ν (a : Fin 2) :
    HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ) := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := (ν a : Measure ℝ)) (X := id)
    (a := means a - σ) (b := means a + σ) aemeasurable_id ?_
  · have hc : (‖means a + σ - (means a - σ)‖₊ / 2) ^ 2 = c := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat]
      rw [show means a + σ - (means a - σ) = 2 * σ by ring, Real.norm_eq_abs,
        abs_of_pos (by linarith [σ_pos])]
      have := σ_sq
      simp only [c] at this ⊢
      push_cast
      nlinarith
    rw [hc] at h
    simpa [mean_def] using h
  · rw [coe_ν]
    exact ae_iff.2 (bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
      (by simp; linarith [σ_pos]) (by simp; linarith [σ_pos]))

/-- The arm after playing `p.1` with reward `p.2`: the same arm if the reward is positive, the
other arm otherwise. -/
def nextArm (p : Fin 2 × ℝ) : Fin 2 :=
  if 0 < p.2 then p.1 else p.1 + 1

/-- The next arm is the same arm after a positive reward and the other arm otherwise. -/
theorem nextArm_def (p : Fin 2 × ℝ) : nextArm p = if 0 < p.2 then p.1 else p.1 + 1 := (rfl)

/-- The choice of the next arm is measurable. -/
theorem measurable_nextArm : Measurable nextArm :=
  Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_fst
    (measurable_fst.add_const 1)

/-- After the reward `means a + σ`, which is positive, the policy stays on the arm. -/
@[simp]
theorem nextArm_add (a : Fin 2) : nextArm (a, means a + σ) = a := by
  have h : 0 < means a + σ := by linarith [neg_abs_le (means a), abs_means_lt a]
  simp [nextArm_def, h]

/-- After the reward `means a - σ`, which is not positive, the policy switches arms. -/
@[simp]
theorem nextArm_sub (a : Fin 2) : nextArm (a, means a - σ) = a + 1 := by
  have h : ¬0 < means a - σ := by linarith [le_abs_self (means a), abs_means_lt a]
  simp [nextArm_def, h]

/-- The policy that plays arm `0` in round `0`, then repeats an arm after a positive reward and
switches otherwise. -/
def policy : Policy (Fin 2) :=
  Policy.deterministic 0 (fun n h ↦ nextArm (h ⟨n, mem_Iic.2 le_rfl⟩))
    fun _ ↦ measurable_nextArm.comp (measurable_pi_apply _)

/-- The policy plays arm `0` in round `0`. -/
@[simp]
theorem policy_first : policy.first = Measure.dirac 0 := by
  rw [policy, Policy.deterministic_first]

/-- In round `n + 1` the policy plays `nextArm` of the arm and reward of round `n`. -/
@[simp]
theorem policy_next (n : ℕ) :
    policy.next n =
      Kernel.deterministic (fun h : Iic n → Fin 2 × ℝ ↦ nextArm (h ⟨n, mem_Iic.2 le_rfl⟩))
        (measurable_nextArm.comp (measurable_pi_apply _)) := by
  rw [policy, Policy.deterministic_next]

/-- The policy plays arm `0` in round `0` and the arm `nextArm (ω n)` in round `n + 1`. -/
theorem playsIn_policy :
    policy.PlaysIn fun t ω ↦ Nat.casesOn t {0} fun n ↦ {nextArm (ω n)} :=
  Policy.deterministic_playsIn (fun _ ↦ rfl) fun n ω ↦ by simp

/-- Almost surely the policy plays arm `0` in round `0` and the arm `nextArm (ω t)` in round
`t + 1`. -/
theorem ae_arm_policy :
    ∀ᵐ ω ∂banditLaw ν policy, (ω 0).1 = 0 ∧ ∀ t, (ω (t + 1)).1 = nextArm (ω t) := by
  have h := ae_forall_mem_of_playsIn (fun _ ↦ rewardKernel ν) playsIn_policy
  rw [banditLaw_def]
  filter_upwards [h] with ω hω
  exact ⟨hω 0, fun t ↦ hω (t + 1)⟩

/-- The pull counts of the arms `0` and `1` before round `t`. -/
def counts (t : ℕ) (ω : ℕ → Fin 2 × ℝ) : ℕ × ℕ :=
  (pullCount 0 t ω, pullCount 1 t ω)

/-- The pull counts before round `t` are those of the arms `0` and `1`. -/
theorem counts_def (t : ℕ) (ω : ℕ → Fin 2 × ℝ) :
    counts t ω = (pullCount 0 t ω, pullCount 1 t ω) := (rfl)

/-- The increment of the pull counts when the arm `a` is played. -/
def bump (a : Fin 2) : ℕ × ℕ :=
  (if a = 0 then 1 else 0, if a = 1 then 1 else 0)

/-- Playing arm `0` adds one play to the first count. -/
@[simp]
theorem bump_zero : bump 0 = (1, 0) := by
  simp [bump]

/-- Playing arm `1` adds one play to the second count. -/
@[simp]
theorem bump_one : bump 1 = (0, 1) := by
  simp [bump]

/-- No arm is played before round `0`. -/
@[simp]
theorem counts_zero (ω : ℕ → Fin 2 × ℝ) : counts 0 ω = (0, 0) := by
  simp [counts_def]

/-- Round `t` adds one play to the arm that it plays. -/
theorem counts_succ (t : ℕ) (ω : ℕ → Fin 2 × ℝ) :
    counts (t + 1) ω = counts t ω + bump (ω t).1 := by
  simp [counts_def, bump, pullCount_succ]

/-- The pull counts are measurable functions of the trajectory. -/
theorem measurable_counts (t : ℕ) : Measurable (counts t) :=
  (measurable_pullCount 0 t).prodMk (measurable_pullCount 1 t)

/-- The pull counts before round `t` depend only on the rounds before `t`. -/
theorem dependsOn_counts (t : ℕ) : DependsOn (counts t) (Set.Iio t) := fun _ _ h ↦ by
  simp only [counts_def, dependsOn_pullCount 0 t h, dependsOn_pullCount 1 t h]

/-- The noise of the first `n` rounds weighted by `w`, which reads the arm played and the pull
counts before the round. -/
def weightedNoise (w : Fin 2 → ℕ × ℕ → ℝ) (n : ℕ) (ω : ℕ → Fin 2 × ℝ) : ℝ :=
  ∑ t ∈ range n, w (ω t).1 (counts t ω) * ((ω t).2 - means (ω t).1)

/-- The weighted noise is the sum over the first `n` rounds of the weight times the centred
reward. -/
theorem weightedNoise_def (w : Fin 2 → ℕ × ℕ → ℝ) (n : ℕ) (ω : ℕ → Fin 2 × ℝ) :
    weightedNoise w n ω = ∑ t ∈ range n, w (ω t).1 (counts t ω) * ((ω t).2 - means (ω t).1) :=
  (rfl)

/-- The weighted noise of no rounds is `0`. -/
@[simp]
theorem weightedNoise_zero (w : Fin 2 → ℕ × ℕ → ℝ) (ω : ℕ → Fin 2 × ℝ) :
    weightedNoise w 0 ω = 0 := by
  simp [weightedNoise_def]

/-- The weighted noise is a measurable function of the trajectory. -/
theorem measurable_weightedNoise (w : Fin 2 → ℕ × ℕ → ℝ) (n : ℕ) :
    Measurable (weightedNoise w n) := by
  refine (range n).measurable_sum fun t _ ↦ ?_
  have hw : Measurable fun ω : ℕ → Fin 2 × ℝ ↦ w (ω t).1 (counts t ω) :=
    (measurable_of_countable (Function.uncurry w)).comp
      ((measurable_fst.comp (measurable_pi_apply t)).prodMk (measurable_counts t))
  have hm : Measurable fun ω : ℕ → Fin 2 × ℝ ↦ means (ω t).1 :=
    (measurable_of_countable means).comp (measurable_fst.comp (measurable_pi_apply t))
  exact hw.mul ((measurable_snd.comp (measurable_pi_apply t)).sub hm)

/-- The weighted noise of the first `n` rounds depends only on the rounds before `n`. -/
theorem dependsOn_weightedNoise (w : Fin 2 → ℕ × ℕ → ℝ) (n : ℕ) :
    DependsOn (weightedNoise w n) (Set.Iio n) := by
  intro ω ω' h
  refine sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_range.1 ht
  rw [h t ht', dependsOn_counts t fun i hi ↦ h i (lt_trans hi ht')]

/-- Round `n` adds its weighted noise. -/
theorem weightedNoise_succ (w : Fin 2 → ℕ × ℕ → ℝ) (n : ℕ) (ω : ℕ → Fin 2 × ℝ) :
    weightedNoise w (n + 1) ω =
      weightedNoise w n ω + w (ω n).1 (counts n ω) * ((ω n).2 - means (ω n).1) :=
  sum_range_succ _ _

/-- The conditional moment generating function of the weighted noise of the remaining `r` rounds,
when the arm `a` is to be played and the pull counts are `k`: each round averages over the two
signs of the reward, staying on the arm after the sign `+` and switching after `-`. -/
def value (w : Fin 2 → ℕ × ℕ → ℝ) (θ : ℝ) : ℕ → Fin 2 → ℕ × ℕ → ℝ
  | 0, _, _ => 1
  | r + 1, a, k =>
    (exp (θ * (w a k * σ)) * value w θ r a (k + bump a) +
      exp (θ * (w a k * -σ)) * value w θ r (a + 1) (k + bump a)) / 2

/-- With no rounds left the value is `1`. -/
@[simp]
theorem value_zero (w : Fin 2 → ℕ × ℕ → ℝ) (θ : ℝ) (a : Fin 2) (k : ℕ × ℕ) :
    value w θ 0 a k = 1 := (rfl)

/-- One more round averages over the two signs of the reward, staying on the arm after the
sign `+` and switching after `-`. -/
theorem value_succ (w : Fin 2 → ℕ × ℕ → ℝ) (θ : ℝ) (r : ℕ) (a : Fin 2) (k : ℕ × ℕ) :
    value w θ (r + 1) a k =
      (exp (θ * (w a k * σ)) * value w θ r a (k + bump a) +
        exp (θ * (w a k * -σ)) * value w θ r (a + 1) (k + bump a)) / 2 := (rfl)

/-- The value of the recursion is nonnegative. -/
private theorem value_nonneg (w : Fin 2 → ℕ × ℕ → ℝ) (θ : ℝ) (r : ℕ) (a : Fin 2) (k : ℕ × ℕ) :
    0 ≤ value w θ r a k := by
  induction r generalizing a k with
  | zero => simp
  | succ r ih =>
    rw [value_succ]
    have := ih a (k + bump a)
    have := ih (a + 1) (k + bump a)
    positivity

/-- The backward recursion: the expectation of the exponential of the weighted noise of the first
`t + r` rounds is that of the first `t` rounds times the value of the remaining `r` rounds at the
arm and pull counts of round `t`. -/
private theorem lintegral_exp_weightedNoise_add (w : Fin 2 → ℕ × ℕ → ℝ) (θ : ℝ) (r t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (exp (θ * weightedNoise w (t + r) ω)) ∂banditLaw ν policy =
      ∫⁻ ω, ENNReal.ofReal (exp (θ * weightedNoise w t ω) * value w θ r (ω t).1 (counts t ω))
        ∂banditLaw ν policy := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    -- The integrand of round `t + 1`, as a function of the past and of the arm and reward of
    -- round `t`.
    let G : (ℕ → Fin 2 × ℝ) → Fin 2 × ℝ → ℝ≥0∞ := fun ω p ↦
      ENNReal.ofReal (exp (θ * weightedNoise w t ω) *
        (exp (θ * (w p.1 (counts t ω) * (p.2 - means p.1))) *
          value w θ r (nextArm p) (counts t ω + bump p.1)))
    have hG : Measurable (Function.uncurry G) := by
      have hk : Measurable fun z : (ℕ → Fin 2 × ℝ) × (Fin 2 × ℝ) ↦ counts t z.1 :=
        (measurable_counts t).comp measurable_fst
      have hw : Measurable fun z : (ℕ → Fin 2 × ℝ) × (Fin 2 × ℝ) ↦ w z.2.1 (counts t z.1) :=
        (measurable_of_countable (Function.uncurry w)).comp (measurable_snd.fst.prodMk hk)
      have hm : Measurable fun z : (ℕ → Fin 2 × ℝ) × (Fin 2 × ℝ) ↦ means z.2.1 :=
        (measurable_of_countable means).comp measurable_snd.fst
      have hv : Measurable fun z : (ℕ → Fin 2 × ℝ) × (Fin 2 × ℝ) ↦
          value w θ r (nextArm z.2) (counts t z.1 + bump z.2.1) :=
        (measurable_of_countable (Function.uncurry (value w θ r))).comp
          ((measurable_nextArm.comp measurable_snd).prodMk
            (hk.add ((measurable_of_countable bump).comp measurable_snd.fst)))
      exact ((((measurable_weightedNoise w t).comp measurable_fst).const_mul θ).exp.mul
        (((hw.mul (measurable_snd.snd.sub hm)).const_mul θ).exp.mul hv)).ennreal_ofReal
    have hdep (p : Fin 2 × ℝ) : DependsOn (fun ω ↦ G ω p) (Set.Iio t) := by
      intro ω ω' h
      simp only [G, dependsOn_weightedNoise w t h, dependsOn_counts t h]
    have hstep : (fun ω ↦ ENNReal.ofReal (exp (θ * weightedNoise w (t + 1) ω) *
          value w θ r (ω (t + 1)).1 (counts (t + 1) ω))) =ᵐ[banditLaw ν policy]
        fun ω ↦ G ω (ω t) := by
      filter_upwards [ae_arm_policy] with ω hω
      simp only [G, weightedNoise_succ, counts_succ, hω.2 t, mul_add, Real.exp_add, mul_assoc]
    rw [← add_assoc, add_right_comm, ih (t + 1), lintegral_congr_ae hstep, banditLaw_def,
      lintegral_envLaw_reward _ _ t hG hdep]
    refine lintegral_congr fun ω ↦ ?_
    set a := (ω t).1
    have hv₁ := value_nonneg w θ r a (counts t ω + bump a)
    have hv₂ := value_nonneg w θ r (a + 1) (counts t ω + bump a)
    rw [rewardKernel_apply, coe_ν, lintegral_bernoulliMeasure, unitInterval.symm_half,
      unitInterval.toNNReal_half, ← smul_add]
    simp only [G, add_sub_cancel_left, sub_sub_cancel_left, nextArm_add, nextArm_sub, value_succ]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring

/-- **The moment generating function of a weighted noise.** For a weight `w` that reads the arm
played and the pull counts before the round, the moment generating function of the weighted
noise of the first `n` rounds is the value of the backward recursion `value` at arm `0` and pull
counts `(0, 0)`. -/
theorem mgf_weightedNoise (w : Fin 2 → ℕ × ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    mgf (weightedNoise w n) (banditLaw ν policy) θ = value w θ n 0 (0, 0) := by
  have h := lintegral_exp_weightedNoise_add w θ n 0
  have h0 : (fun ω ↦ ENNReal.ofReal (exp (θ * weightedNoise w 0 ω) *
      value w θ n (ω 0).1 (counts 0 ω))) =ᵐ[banditLaw ν policy]
        fun _ ↦ ENNReal.ofReal (value w θ n 0 (0, 0)) := by
    filter_upwards [ae_arm_policy] with ω hω
    simp [hω.1]
  rw [zero_add, lintegral_congr_ae h0, lintegral_const, measure_univ, mul_one] at h
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (exp_pos _).le)
    (((measurable_weightedNoise w n).const_mul θ).exp.aestronglyMeasurable), h,
    ENNReal.toReal_ofReal (value_nonneg w θ n 0 (0, 0))]

/-- The weight of the first two plays of arm `0`. -/
def firstTwoWeight (a : Fin 2) (k : ℕ × ℕ) : ℝ :=
  if a = 0 ∧ k.1 < 2 then 1 else 0

/-- The weight of the first two plays of arm `0` is `1` on those plays and `0` elsewhere. -/
theorem firstTwoWeight_def (a : Fin 2) (k : ℕ × ℕ) :
    firstTwoWeight a k = if a = 0 ∧ k.1 < 2 then 1 else 0 := (rfl)

/-- The weight of the first two plays of arm `0` minus that of the first two plays of arm `1`. -/
def firstTwoDiffWeight (a : Fin 2) (k : ℕ × ℕ) : ℝ :=
  firstTwoWeight a k - if a = 1 ∧ k.2 < 2 then 1 else 0

/-- The difference weight is the weight of the first two plays of arm `0` minus the indicator of
the first two plays of arm `1`. -/
theorem firstTwoDiffWeight_def (a : Fin 2) (k : ℕ × ℕ) :
    firstTwoDiffWeight a k = firstTwoWeight a k - if a = 1 ∧ k.2 < 2 then 1 else 0 := (rfl)

/-- The centred sum of the first two rewards of arm `0` is a weighted noise. -/
theorem prefixNoise_eq_weightedNoise (n : ℕ) :
    prefixNoise ν 0 2 n = weightedNoise firstTwoWeight n := by
  funext ω
  rw [prefixNoise_def, weightedNoise_def]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases h : (ω t).1 = 0 <;> simp [firstTwoWeight_def, counts_def, h]

/-- The difference of the centred sums of the first two rewards of the two arms is a weighted
noise. -/
theorem prefixNoise_sub_eq_weightedNoise (n : ℕ) :
    (fun ω ↦ prefixNoise ν 0 2 n ω - prefixNoise ν 1 2 n ω) =
      weightedNoise firstTwoDiffWeight n := by
  ext ω
  rw [prefixNoise_def, prefixNoise_def, weightedNoise_def, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rcases Fin.exists_fin_two.1 ⟨(ω t).1, rfl⟩ with h | h <;>
    simp [firstTwoDiffWeight_def, firstTwoWeight_def, counts_def, h]

/-- **Six rounds, the first two rewards of arm `0`.** The moment generating function of their
centred sum is `u² / 4 + 31 / 64 + u⁻¹ / 32 + 15 u⁻² / 64` with `u = exp (θ σ)`. -/
theorem mgf_prefixNoise_six (θ : ℝ) :
    mgf (prefixNoise ν 0 2 6) (banditLaw ν policy) θ =
      exp (θ * σ) ^ 2 / 4 + 31 / 64 + (exp (θ * σ))⁻¹ / 32 + 15 * (exp (θ * σ) ^ 2)⁻¹ / 64 := by
  rw [prefixNoise_eq_weightedNoise, mgf_weightedNoise]
  simp only [value_succ, value_zero, firstTwoWeight_def]
  simp [Real.exp_neg]
  field_simp
  ring

/-- **Six rounds, the difference of the first two rewards of the two arms.** With
`u = exp (θ σ)`, its moment generating function is
`u⁴ / 64 + 5 u³ / 64 + 3 u² / 16 + 5 u / 64 + 21 / 64 + 15 u⁻² / 64 + u⁻³ / 32 + 3 u⁻⁴ / 64`. -/
theorem mgf_prefixNoise_sub_six (θ : ℝ) :
    mgf (fun ω ↦ prefixNoise ν 0 2 6 ω - prefixNoise ν 1 2 6 ω) (banditLaw ν policy) θ =
      exp (θ * σ) ^ 4 / 64 + 5 * exp (θ * σ) ^ 3 / 64 + 3 * exp (θ * σ) ^ 2 / 16 +
        5 * exp (θ * σ) / 64 + 21 / 64 + 15 * (exp (θ * σ) ^ 2)⁻¹ / 64 +
        (exp (θ * σ) ^ 3)⁻¹ / 32 + 3 * (exp (θ * σ) ^ 4)⁻¹ / 64 := by
  rw [prefixNoise_sub_eq_weightedNoise, mgf_weightedNoise]
  simp only [value_succ, value_zero, firstTwoDiffWeight_def, firstTwoWeight_def]
  simp [Real.exp_neg]
  field_simp
  ring

/-! ### The comparison with the sub-Gaussian bounds -/

/-- The moment generating function at `1` of the centred sum of the first two rewards of arm `0`
is at most `exp 0.7`, the bound `exp (c * 2 / 2)` of `hasSubgaussianMGF_prefixNoise`. -/
theorem mgf_prefixNoise_six_one_le :
    mgf (prefixNoise ν 0 2 6) (banditLaw ν policy) 1 ≤ exp (7 / 10) := by
  refine ((hasSubgaussianMGF_prefixNoise ν policy 0 (hasSubgaussianMGF_ν 0) 2 6).mgf_le 1).trans
    (le_of_eq ?_)
  simp only [c, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num

/-- The moment generating function at `1` of the difference of the centred sums of the first two
rewards of the two arms is at most `exp 1.4`, the bound `exp (c * 4 / 2)` of
`hasSubgaussianMGF_prefixNoise_sub`. -/
theorem mgf_prefixNoise_sub_six_one_le :
    mgf (fun ω ↦ prefixNoise ν 0 2 6 ω - prefixNoise ν 1 2 6 ω) (banditLaw ν policy) 1 ≤
      exp (14 / 10) := by
  refine ((hasSubgaussianMGF_prefixNoise_sub ν policy 0 (hasSubgaussianMGF_ν 0) 1
    (hasSubgaussianMGF_ν 1) 2 6).mgf_le 1).trans (le_of_eq ?_)
  simp only [c, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num

/-! ### Numerical values -/

/-- `σ = √0.7 = 0.8366600…`. -/
private theorem σ_mem_Ioo : σ ∈ Set.Ioo 0.83666 0.836661 := by
  have h := σ_sq
  have h0 := σ_pos
  constructor <;> nlinarith

/-- `exp σ = 2.3086432…` lies strictly between `2.308643` and `2.308646`. -/
private theorem exp_σ_mem_Ioo : exp σ ∈ Set.Ioo 2.308643 2.308646 := by
  obtain ⟨h₁, h₂⟩ := σ_mem_Ioo
  -- The Taylor polynomial of degree `9` and its remainder bound.
  constructor
  · calc (2.308643 : ℝ) < ∑ i ∈ range 10, (0.83666 : ℝ) ^ i / i.factorial := by
          norm_num [sum_range_succ, Nat.factorial]
      _ ≤ exp 0.83666 := Real.sum_le_exp_of_nonneg (by norm_num) 10
      _ < exp σ := Real.exp_lt_exp.2 h₁
  · calc exp σ < exp 0.836661 := Real.exp_lt_exp.2 h₂
      _ ≤ (∑ i ∈ range 10, (0.836661 : ℝ) ^ i / i.factorial) +
          0.836661 ^ 10 * (10 + 1) / (Nat.factorial 10 * 10) :=
        Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
      _ < 2.308646 := by norm_num [sum_range_succ, Nat.factorial]

/-- The bounds on `exp σ` for its nonzero powers and their inverses. -/
private theorem exp_σ_pow_mem_Ioo {n : ℕ} (hn : n ≠ 0) :
    exp σ ^ n ∈ Set.Ioo ((2.308643 : ℝ) ^ n) (2.308646 ^ n) ∧
      (exp σ ^ n)⁻¹ ∈ Set.Ioo ((2.308646 : ℝ) ^ n)⁻¹ ((2.308643 : ℝ) ^ n)⁻¹ := by
  obtain ⟨h₁, h₂⟩ := exp_σ_mem_Ioo
  have hl : (2.308643 : ℝ) ^ n < exp σ ^ n := by gcongr
  have hu : exp σ ^ n < (2.308646 : ℝ) ^ n := pow_lt_pow_left₀ h₂ (exp_pos _).le hn
  exact ⟨⟨hl, hu⟩, by gcongr, by gcongr⟩

/-- `E exp S = 1.8743` to four decimals, for the centred sum `S` of the first two rewards of
arm `0` in six rounds. -/
theorem abs_mgf_prefixNoise_six_one_sub_lt :
    |mgf (prefixNoise ν 0 2 6) (banditLaw ν policy) 1 - 1.8743| < 0.00005 := by
  obtain ⟨-, hi₁, hi₁'⟩ := exp_σ_pow_mem_Ioo one_ne_zero
  obtain ⟨⟨h₂, h₂'⟩, hi₂, hi₂'⟩ := exp_σ_pow_mem_Ioo two_ne_zero
  rw [mgf_prefixNoise_six, one_mul, abs_sub_lt_iff]
  norm_num at hi₁ hi₁' h₂ h₂' hi₂ hi₂' ⊢
  constructor <;> linarith [hi₁, hi₁', h₂, h₂', hi₂, hi₂']

/-- `E exp (-S) = 1.8526` to four decimals. -/
theorem abs_mgf_prefixNoise_six_neg_one_sub_lt :
    |mgf (prefixNoise ν 0 2 6) (banditLaw ν policy) (-1) - 1.8526| < 0.00005 := by
  obtain ⟨h₁, h₁'⟩ := exp_σ_mem_Ioo
  obtain ⟨⟨h₂, h₂'⟩, hi₂, hi₂'⟩ := exp_σ_pow_mem_Ioo two_ne_zero
  rw [mgf_prefixNoise_six, neg_one_mul, Real.exp_neg, inv_inv, inv_pow, inv_inv,
    abs_sub_lt_iff]
  norm_num at h₁ h₁' h₂ h₂' hi₂ hi₂' ⊢
  constructor <;> linarith [h₁, h₁', h₂, h₂', hi₂, hi₂']

/-- `E exp S' = 2.9612` to four decimals, for the difference `S'` of the centred sums of the first
two rewards of the two arms in six rounds. -/
theorem abs_mgf_prefixNoise_sub_six_one_sub_lt :
    |mgf (fun ω ↦ prefixNoise ν 0 2 6 ω - prefixNoise ν 1 2 6 ω) (banditLaw ν policy) 1 -
      2.9612| < 0.00005 := by
  obtain ⟨h₁, h₁'⟩ := exp_σ_mem_Ioo
  obtain ⟨⟨h₂, h₂'⟩, hi₂, hi₂'⟩ := exp_σ_pow_mem_Ioo two_ne_zero
  obtain ⟨⟨h₃, h₃'⟩, hi₃, hi₃'⟩ := exp_σ_pow_mem_Ioo three_ne_zero
  obtain ⟨⟨h₄, h₄'⟩, hi₄, hi₄'⟩ := exp_σ_pow_mem_Ioo four_ne_zero
  rw [mgf_prefixNoise_sub_six, one_mul, abs_sub_lt_iff]
  norm_num at h₁ h₁' h₂ h₂' hi₂ hi₂' h₃ h₃' hi₃ hi₃' h₄ h₄' hi₄ hi₄' ⊢
  constructor <;> linarith [h₁, h₁', h₂, h₂', hi₂, hi₂', h₃, h₃', hi₃, hi₃', h₄, h₄', hi₄, hi₄']

end TauCeti.Examples.BanditSignedRewards
