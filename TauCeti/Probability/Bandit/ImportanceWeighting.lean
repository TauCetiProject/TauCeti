/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Policy

/-!
# Importance weighting under a sampling policy

For a vector `p : ι → ℝ` of sampling probabilities, the loss-based importance-weighted estimate of
the reward of the arm `a`, after the arm `b` was played and gave the reward `x`, is
`1 - [b = a] (1 - x) / p a` (`TauCeti.Bandit.importanceWeightedEstimate`). When `p` is a
probability vector with `p a ≠ 0`, its average over `b ~ p` is the reward of `a`, whatever the
rewards of the other arms (`TauCeti.Bandit.sum_mul_importanceWeightedEstimate`), and it is at most
`1` when `x ≤ 1` and `0 ≤ p a`.

A policy samples from `p : ℕ → (ℕ → ι × ℝ) → ι → ℝ` (`TauCeti.Bandit.Policy.SamplesFrom`) if it
plays the arm of round `t` with the probabilities `p t ω`. The importance-weighting identities
below hold for every policy sampling from positive probabilities and every environment of Markov
kernels.

## Main statements

* `TauCeti.Bandit.Policy.SamplesFrom.lintegral_envLaw`: under a policy sampling from `p` and any
  environment, the arm of round `t` is drawn from `p t ω` given the earlier rounds.
* `TauCeti.Bandit.Policy.SamplesFrom.integral_ite_arm_smul`,
  `TauCeti.Bandit.Policy.SamplesFrom.integral_importanceWeightedEstimate`: importance weighting by
  positive sampling probabilities is unbiased.
* `TauCeti.Bandit.Policy.SamplesFrom.integral_sum_one_sub_importanceWeightedEstimate`: the
  expectation of the sum over the arms of `1` minus their importance-weighted estimates.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), equations (11.6) and (11.7).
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

end TauCeti.Bandit
