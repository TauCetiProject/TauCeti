/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.ImportanceWeighting
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# The Exp3 policy

Exp3 with learning rate `η` keeps the sums `TauCeti.Bandit.exp3Est η t ω a` of the
importance-weighted estimates `TauCeti.Bandit.importanceWeightedEstimate` over the rounds before
`t` and samples the arm of round `t` from their softmax `TauCeti.Bandit.exp3Prob η t ω`. A policy is
the Exp3 policy (`TauCeti.Bandit.IsExp3`) if it plays the uniform law in round `0` and
`exp3Prob η (n + 1) ω` after the history through round `n`; for every `η` there is exactly one such
policy (`TauCeti.Bandit.isExp3_iff_eq_exp3Policy`). The Exp3 policy samples from `exp3Prob η`
(`TauCeti.Bandit.IsExp3.samplesFrom`), so the importance-weighting identities for policies sampling
from positive probabilities apply to it.

## Main statements

* `TauCeti.Bandit.dependsOn_exp3Est`, `TauCeti.Bandit.dependsOn_exp3Prob`: the estimates and the
  probabilities of round `t` are functions of the rounds before `t`.
* `TauCeti.Bandit.exp3Prob_pos`, `TauCeti.Bandit.sum_exp3Prob`: the sampling probabilities form a
  probability vector with no zero coordinate.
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

/-! ### Unbiasedness of the Exp3 estimates -/

section Law

variable [DecidableEq ι] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {η : ℝ} {π : Policy ι} (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]

omit [MeasurableSingletonClass ι] in
/-- The Exp3 policy samples the arm of round `t` from `exp3Prob η t ω`. -/
theorem IsExp3.samplesFrom (hπ : IsExp3 η π) : π.SamplesFrom (exp3Prob η) :=
  Policy.samplesFrom_iff.2 ⟨hπ.first_singleton, hπ.2⟩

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
