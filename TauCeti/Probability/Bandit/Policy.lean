/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.HasLaw

/-!
# Bandit policies and the law of their interaction with an environment

A bandit learner chooses, in each round `t : ℕ`, an arm in a measurable space `ι` and then
observes a real reward. A trajectory is `ω : ℕ → ι × ℝ`, with arm `(ω t).1` and reward
`(ω t).2` in round `t`; the history through round `n` is `Preorder.frestrictLe n ω`.

* `TauCeti.Bandit.Policy ι` is a history-dependent randomized policy: the law `first` of the arm
  of round `0` and Markov kernels `next n` choosing the arm of round `n + 1` from the history
  through round `n`.
* An environment is a sequence `ρ : ℕ → Kernel ι ℝ` of Markov kernels: the reward of round `t` is
  drawn from `ρ t` at the arm played.
* `TauCeti.Bandit.envLaw ρ π` is the law on trajectories of the interaction of `π` with `ρ`,
  built by Mathlib's Ionescu–Tulcea construction `ProbabilityTheory.Kernel.trajMeasure` from the
  joint step `TauCeti.Bandit.envStep ρ π n`, which draws the next arm from the policy and then
  its reward from the environment.
* `TauCeti.Bandit.lintegral_envLaw_reward` averages over the current reward with the history
  and selected arm fixed.
* `TauCeti.Bandit.lintegral_prod_range_envLaw_le_one` bounds the expectation of a product of
  nonnegative factors whose averages over the current reward are at most one.
* `TauCeti.Bandit.Policy.PlaysIn π S` says that the policy chooses, at every history, an arm in
  the prescribed set `S t ω`. When `ι` is countable with measurable singletons, under it the arm
  of every round lies in its set almost surely (`TauCeti.Bandit.ae_forall_mem_of_playsIn`).

We prove the joint and conditional laws of the next arm and reward given the history, and their
integral form; that these identities characterize `envLaw ρ π` (`TauCeti.Bandit.eq_envLaw`); and
that the law depends on the kernels of the policy only almost everywhere
(`TauCeti.Bandit.envLaw_congr`). In every round the arm and reward have the law of the arm
followed by the environment (`TauCeti.Bandit.envLaw_map_eval`), which gives the law of the reward
of one round (`TauCeti.Bandit.envLaw_map_reward`), in particular when the round plays one arm
almost surely (`TauCeti.Bandit.envLaw_map_reward_of_ae_arm_eq`), and its expectations
(`TauCeti.Bandit.integral_ite_arm`, `TauCeti.Bandit.integral_arm_reward`).
Deterministic policies (`TauCeti.Bandit.Policy.deterministic`)
play in the sets containing their choices, so that for a nonempty countable type of arms every
family of nonempty sets determined by the past, with measurable membership events, is played in by
some deterministic policy (`TauCeti.Bandit.Policy.exists_playsIn`). Under the constant policy at an
arm (`TauCeti.Bandit.Policy.const`) every round plays that arm almost surely
(`TauCeti.Bandit.ae_forall_arm_eq_const`).

The policy of a Markov decision process, `TauCeti.HistoryPolicy`, conditions each action on the
current state; a bandit has no state, and its reward is drawn after the arm, so its trajectory
pairs each arm with the reward that follows it.

See T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Definition 4.7 for policies and
Sections 4.6–4.7 and Proposition 4.8 for the law of the interaction and its uniqueness.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Bandit

variable (ι : Type*) [MeasurableSpace ι]

/-- A history-dependent randomized bandit policy on the arms `ι` with real rewards: the law
`first` of the arm of round `0` and, for each `n`, a Markov kernel `next n` choosing the arm of
round `n + 1` from the arms and rewards of rounds `0, …, n`. -/
structure Policy where
  /-- The law of the arm of round `0`. -/
  first : Measure ι
  /-- The law of the arm of round `n + 1`, given the arms and rewards of rounds `0, …, n`. -/
  next (n : ℕ) : Kernel ((_ : Iic n) → ι × ℝ) ι
  /-- The law of the first arm is a probability measure. -/
  isProbabilityMeasure_first : IsProbabilityMeasure first
  /-- Every later arm distribution has total mass one. -/
  isMarkovKernel_next : ∀ n, IsMarkovKernel (next n)

attribute [instance] Policy.isProbabilityMeasure_first Policy.isMarkovKernel_next

variable {ι}

namespace Policy

/-- Policies are equal when their first laws and their kernels agree. -/
@[ext]
theorem ext {π π' : Policy ι} (hfirst : π.first = π'.first) (hnext : ∀ n, π.next n = π'.next n) :
    π = π' := by
  cases π
  cases π'
  cases hfirst
  cases funext hnext
  rfl

end Policy

section Law

variable (ρ : ℕ → Kernel ι ℝ) (π : Policy ι)

/-- The joint step of the interaction after round `n`: the arm of round `n + 1` is drawn from the
policy at the history through round `n`, and its reward from `ρ (n + 1)` at that arm. -/
def envStep (n : ℕ) : Kernel ((_ : Iic n) → ι × ℝ) (ι × ℝ) :=
  π.next n ⊗ₖ (ρ (n + 1)).prodMkLeft ((_ : Iic n) → ι × ℝ)

/-- The joint step is the composition-product of the policy's kernel and the environment. -/
theorem envStep_def (n : ℕ) :
    envStep ρ π n = π.next n ⊗ₖ (ρ (n + 1)).prodMkLeft ((_ : Iic n) → ι × ℝ) := (rfl)

instance (n : ℕ) [IsMarkovKernel (ρ (n + 1))] : IsMarkovKernel (envStep ρ π n) := by
  rw [envStep_def]
  infer_instance

/-- The arm marginal of the joint step is the policy's kernel. -/
@[simp]
theorem fst_envStep (n : ℕ) [IsMarkovKernel (ρ (n + 1))] : (envStep ρ π n).fst = π.next n := by
  rw [envStep_def, Kernel.fst_compProd]

variable [∀ t, IsMarkovKernel (ρ t)]

/-- The law on trajectories `ℕ → ι × ℝ` of the interaction of the policy `π` with the environment
`ρ`: the first arm is drawn from `π.first` and its reward from `ρ 0`, and after round `n` the next
arm and reward are drawn from the joint step `envStep ρ π n`. -/
def envLaw : Measure (ℕ → ι × ℝ) :=
  Kernel.trajMeasure (X := fun _ ↦ ι × ℝ) (π.first ⊗ₘ ρ 0) (envStep ρ π)

/-- The law of the interaction is the trajectory measure of the joint steps. -/
theorem envLaw_def :
    envLaw ρ π = Kernel.trajMeasure (X := fun _ ↦ ι × ℝ) (π.first ⊗ₘ ρ 0) (envStep ρ π) := (rfl)

instance : IsProbabilityMeasure (envLaw ρ π) := by
  rw [envLaw_def]
  infer_instance

/-- In round `0`, the arm and reward have law `π.first ⊗ₘ ρ 0`. -/
@[simp]
theorem envLaw_map_eval_zero : (envLaw ρ π).map (fun ω ↦ ω 0) = π.first ⊗ₘ ρ 0 := by
  rw [envLaw_def, Kernel.trajMeasure_map_eval_zero]

/-- The arm of round `0` has law `π.first`. -/
@[simp]
theorem envLaw_map_arm_zero : (envLaw ρ π).map (fun ω ↦ (ω 0).1) = π.first := by
  calc
    _ = ((envLaw ρ π).map (fun ω ↦ ω 0)).fst :=
      (Measure.map_map measurable_fst (measurable_pi_apply 0)).symm
    _ = _ := by rw [envLaw_map_eval_zero, Measure.fst_compProd]

/-- The law of the history through round `n` and the arm and reward of round `n + 1` is the law of
the history followed by the joint step. -/
theorem envLaw_map_history_succ (n : ℕ) :
    (envLaw ρ π).map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
      (envLaw ρ π).map (frestrictLe n) ⊗ₘ envStep ρ π n := by
  rw [envLaw_def]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

/-- The law of the history through round `n` and the arm of round `n + 1` is the law of the
history followed by the policy's kernel. -/
theorem envLaw_map_history_arm_succ (n : ℕ) :
    (envLaw ρ π).map (fun ω ↦ (frestrictLe n ω, (ω (n + 1)).1)) =
      (envLaw ρ π).map (frestrictLe n) ⊗ₘ π.next n := by
  have h := congrArg (fun μ : Measure (((_ : Iic n) → ι × ℝ) × (ι × ℝ)) ↦
    μ.map (Prod.map id Prod.fst)) (envLaw_map_history_succ ρ π n)
  rw [Measure.map_map (measurable_id.prodMap measurable_fst) (by fun_prop),
    ← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, fst_envStep] at h
  exact h

/-- The law of the history through round `n`, the arm of round `n + 1` and its reward is the law
of the history and the arm followed by the environment at that arm. -/
theorem envLaw_map_history_arm_reward_succ (n : ℕ) :
    (envLaw ρ π).map (fun ω ↦ ((frestrictLe n ω, (ω (n + 1)).1), (ω (n + 1)).2)) =
      (envLaw ρ π).map (fun ω ↦ (frestrictLe n ω, (ω (n + 1)).1)) ⊗ₘ
        (ρ (n + 1)).prodMkLeft ((_ : Iic n) → ι × ℝ) := by
  have h := congrArg (fun μ : Measure (((_ : Iic n) → ι × ℝ) × (ι × ℝ)) ↦
    μ.map MeasurableEquiv.prodAssoc.symm) (envLaw_map_history_succ ρ π n)
  rw [Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), envStep_def,
    Measure.compProd_assoc, ← envLaw_map_history_arm_succ] at h
  exact h

/-- In every round `t`, the arm and reward have the law of the arm followed by the environment
`ρ t` at that arm. -/
theorem envLaw_map_eval (t : ℕ) :
    (envLaw ρ π).map (fun ω ↦ ω t) = (envLaw ρ π).map (fun ω ↦ (ω t).1) ⊗ₘ ρ t := by
  cases t with
  | zero => rw [envLaw_map_eval_zero, envLaw_map_arm_zero]
  | succ n =>
    have h := congrArg (fun μ : Measure ((((_ : Iic n) → ι × ℝ) × ι) × ℝ) ↦
      μ.map (Prod.map Prod.snd id)) (envLaw_map_history_arm_reward_succ ρ π n)
    -- `Kernel.prodMkLeft` is by definition the pullback of a kernel along `Prod.snd`.
    rw [Measure.map_map (by fun_prop) (by fun_prop), Kernel.prodMkLeft,
      Measure.map_prodMap_compProd_comap, Measure.map_map measurable_snd (by fun_prop)] at h
    simpa only [Function.comp_def, Prod.map_apply, id_eq, Prod.mk.eta] using h

/-- In every round `t`, the reward has the law `ρ t ∘ₘ μ`, where `μ` is the law of the arm: the
mixture of the reward laws of the arms. -/
theorem envLaw_map_reward (t : ℕ) :
    (envLaw ρ π).map (fun ω ↦ (ω t).2) = ρ t ∘ₘ (envLaw ρ π).map (fun ω ↦ (ω t).1) := by
  rw [← Measure.snd_compProd, ← envLaw_map_eval, Measure.snd,
    Measure.map_map measurable_snd (measurable_pi_apply t), Function.comp_def]

/-- In round `0`, a function of the arm and reward integrates as the reward integral at each arm,
averaged over the law of the first arm. -/
theorem lintegral_envLaw_zero {f : ι × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω 0) ∂envLaw ρ π = ∫⁻ a, ∫⁻ x, f (a, x) ∂ρ 0 a ∂π.first := by
  rw [← lintegral_map hf (measurable_pi_apply 0), envLaw_map_eval_zero,
    Measure.lintegral_compProd hf]

/-- The integral form of `envLaw_map_history_succ`: a function of the history through round `n`
and of the arm and reward of round `n + 1` integrates as the reward integral at each arm, averaged
over the policy's choice at the history. -/
theorem lintegral_envLaw_succ (n : ℕ) {f : ((_ : Iic n) → ι × ℝ) → ι × ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (frestrictLe n ω) (ω (n + 1)) ∂envLaw ρ π =
      ∫⁻ ω, ∫⁻ a, ∫⁻ x, f (frestrictLe n ω) (a, x) ∂ρ (n + 1) a
        ∂π.next n (frestrictLe n ω) ∂envLaw ρ π := by
  have hstep (h : (_ : Iic n) → ι × ℝ) :
      ∫⁻ p, f h p ∂envStep ρ π n h = ∫⁻ a, ∫⁻ x, f h (a, x) ∂ρ (n + 1) a ∂π.next n h := by
    rw [envStep_def, Kernel.lintegral_compProd _ _ _ (f := f h) (hf.comp measurable_prodMk_left)]
    simp
  calc ∫⁻ ω, f (frestrictLe n ω) (ω (n + 1)) ∂envLaw ρ π
      = ∫⁻ q, Function.uncurry f q ∂(envLaw ρ π).map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) := by
        rw [lintegral_map hf (by fun_prop)]
        simp only [Function.uncurry_apply_pair]
    _ = ∫⁻ h, ∫⁻ p, f h p ∂envStep ρ π n h ∂(envLaw ρ π).map (frestrictLe n) := by
        rw [envLaw_map_history_succ, Measure.lintegral_compProd hf]
        simp
    _ = ∫⁻ ω, ∫⁻ p, f (frestrictLe n ω) p ∂envStep ρ π n (frestrictLe n ω) ∂envLaw ρ π :=
        lintegral_map hf.lintegral_kernel_prod_right' (measurable_frestrictLe n)
    _ = _ := by simp_rw [hstep]

/-- The form of `lintegral_envLaw_succ` in which the history argument of `f` is the whole
trajectory, of which `f` may read only the rounds through `n`: a function of these rounds and of
the arm and reward of round `n + 1` integrates as the reward integral at each arm, averaged over
the policy's choice at the history through round `n`. -/
theorem lintegral_envLaw_succ_of_dependsOn (n : ℕ) {f : (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f))
    (hdep : ∀ p, DependsOn (fun ω ↦ f ω p) (Set.Iio (n + 1))) :
    ∫⁻ ω, f ω (ω (n + 1)) ∂envLaw ρ π =
      ∫⁻ ω, ∫⁻ a, ∫⁻ x, f ω (a, x) ∂ρ (n + 1) a ∂π.next n (frestrictLe n ω) ∂envLaw ρ π := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (envLaw ρ π)
  -- Complete each finite history arbitrarily. Predictability makes the completion irrelevant.
  let F : ((_ : Iic n) → ι × ℝ) → ι × ℝ → ℝ≥0∞ := fun h p ↦
    f (Function.updateFinset ω₀ (Iic n) h) p
  have hF : Measurable (Function.uncurry F) :=
    hf.comp ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd)
  have heq (ω : ℕ → ι × ℝ) (p : ι × ℝ) : f ω p = F (frestrictLe n ω) p :=
    hdep p fun i hi ↦ by
      have hi' : i ≤ n := Nat.le_of_lt_succ hi
      simp [Function.updateFinset, hi']
  simp_rw [heq]
  exact lintegral_envLaw_succ ρ π n hF

/-- A nonnegative function of the past and the current arm and reward can be averaged
first over the reward law of the selected arm. The trajectory argument of `f` may only
read rounds strictly before `t`. -/
theorem lintegral_envLaw_reward (t : ℕ) {f : (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hdep : ∀ p, DependsOn (fun ω ↦ f ω p) (Set.Iio t)) :
    ∫⁻ ω, f ω (ω t) ∂envLaw ρ π =
      ∫⁻ ω, ∫⁻ x, f ω ((ω t).1, x) ∂ρ t (ω t).1 ∂envLaw ρ π := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (envLaw ρ π)
  cases t with
  | zero =>
    have h (ω : ℕ → ι × ℝ) (p : ι × ℝ) : f ω p = f ω₀ p := hdep p (by simp)
    simp only [h]
    rw [lintegral_envLaw_zero ρ π hf.of_uncurry_left,
      ← envLaw_map_arm_zero ρ π, lintegral_map hf.of_uncurry_left.lintegral_kernel_prod_right'
        (by fun_prop)]
  | succ n =>
    let g : (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞ := fun ω p ↦ ∫⁻ x, f ω (p.1, x) ∂ρ (n + 1) p.1
    have hg : Measurable (Function.uncurry g) :=
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))
        ).lintegral_kernel_prod_right' (κ := (ρ (n + 1)).comap (fun q ↦ q.2.1) (by fun_prop))
    rw [lintegral_envLaw_succ_of_dependsOn ρ π n hf hdep,
      lintegral_envLaw_succ_of_dependsOn ρ π n hg
        fun p _ _ h ↦ lintegral_congr fun x ↦ hdep (p.1, x) h]
    simp [g]

/-- A product of factors chosen from past rounds and evaluated at the current arm and
reward has expectation at most one if each factor averages to at most one under the
selected arm's reward law, almost surely. -/
theorem lintegral_prod_range_envLaw_le_one (n : ℕ)
    {f : ℕ → (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞}
    (hf : ∀ t < n, Measurable (Function.uncurry (f t)))
    (hdep : ∀ t < n, ∀ p, DependsOn (fun ω ↦ f t ω p) (Set.Iio t))
    (havg : ∀ t < n, ∀ᵐ ω ∂envLaw ρ π, ∫⁻ x, f t ω ((ω t).1, x) ∂ρ t (ω t).1 ≤ 1) :
    ∫⁻ ω, ∏ t ∈ range n, f t ω (ω t) ∂envLaw ρ π ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P (ω : ℕ → ι × ℝ) := ∏ t ∈ range n, f t ω (ω t)
    have hP : Measurable P :=
      (range n).measurable_prod fun t ht ↦
        (hf t (Nat.lt_succ_of_lt (mem_range.mp ht))).comp
          (measurable_id.prodMk (measurable_pi_apply t))
    have hdP : DependsOn P (Set.Iio n) := by
      intro ω ω' h
      refine prod_congr rfl fun t ht ↦ ?_
      have ht' := mem_range.mp ht
      rw [h t ht']
      exact hdep t (Nat.lt_succ_of_lt ht') _ fun i hi ↦ h i (lt_trans hi ht')
    have hn := Nat.lt_succ_self n
    have hstep := lintegral_envLaw_reward ρ π n (f := fun ω p ↦ P ω * f n ω p)
      ((hP.comp measurable_fst).mul (hf n hn))
      (fun p _ _ h ↦ congrArg₂ (· * ·) (hdP h) (hdep n hn p h))
    simp_rw [prod_range_succ]
    rw [hstep]
    refine le_trans (b := ∫⁻ ω, P ω ∂envLaw ρ π) (lintegral_mono_ae ?_)
      (ih (fun t ht ↦ hf t (ht.trans hn)) (fun t ht ↦ hdep t (ht.trans hn))
        fun t ht ↦ havg t (ht.trans hn))
    filter_upwards [havg n hn] with ω hω
    have hm : Measurable fun x ↦ f n ω ((ω n).1, x) :=
      (hf n hn).of_uncurry_left.comp measurable_prodMk_left
    rw [lintegral_const_mul _ hm]
    exact mul_le_of_le_one_right bot_le hω

/-- Given the history through round `n`, the arm of round `n + 1` has the conditional law
`π.next n`. -/
theorem condDistrib_arm_succ [StandardBorelSpace ι] [Nonempty ι] (n : ℕ) :
    condDistrib (fun ω ↦ (ω (n + 1)).1) (frestrictLe n) (envLaw ρ π)
      =ᵐ[(envLaw ρ π).map (frestrictLe n)] π.next n :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop)
    (envLaw_map_history_arm_succ ρ π n)

/-- Given the history through round `n` and the arm of round `n + 1`, the reward of round `n + 1`
has the conditional law `ρ (n + 1)` at that arm. -/
theorem condDistrib_reward_succ (n : ℕ) :
    condDistrib (fun ω ↦ (ω (n + 1)).2) (fun ω ↦ (frestrictLe n ω, (ω (n + 1)).1)) (envLaw ρ π)
      =ᵐ[(envLaw ρ π).map (fun ω ↦ (frestrictLe n ω, (ω (n + 1)).1))]
        (ρ (n + 1)).prodMkLeft ((_ : Iic n) → ι × ℝ) :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop)
    (envLaw_map_history_arm_reward_succ ρ π n)

/-- Given the arm of round `0`, the reward of round `0` has the conditional law `ρ 0` at that
arm. -/
theorem condDistrib_reward_zero :
    condDistrib (fun ω ↦ (ω 0).2) (fun ω ↦ (ω 0).1) (envLaw ρ π) =ᵐ[π.first] ρ 0 := by
  rw [← envLaw_map_arm_zero ρ π]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop) ?_
  rw [envLaw_map_arm_zero, ← envLaw_map_eval_zero]

/-- **Uniqueness of the law of the interaction.** A measure on trajectories under which the arm
and reward of round `0` have law `π.first ⊗ₘ ρ 0`, and under which the history through each round
`n` is followed by the joint step `envStep ρ π n`, is `envLaw ρ π`. -/
theorem eq_envLaw {P : Measure (ℕ → ι × ℝ)} (h₀ : P.map (fun ω ↦ ω 0) = π.first ⊗ₘ ρ 0)
    (hsucc : ∀ n, P.map (fun ω ↦ (frestrictLe n ω, ω (n + 1))) =
      P.map (frestrictLe n) ⊗ₘ envStep ρ π n) :
    P = envLaw ρ π :=
  Kernel.eq_trajMeasure (X := fun _ ↦ ι × ℝ) h₀ hsucc

/-- **Congruence of the law of the interaction.** Two policies with the same first law, whose
kernels agree at almost every history of the interaction of the first, have the same law of the
interaction. -/
theorem envLaw_congr {π π' : Policy ι} (hfirst : π.first = π'.first)
    (hnext : ∀ n, π.next n =ᵐ[(envLaw ρ π).map (frestrictLe n)] π'.next n) :
    envLaw ρ π = envLaw ρ π' := by
  have hstep (n : ℕ) : envStep ρ π n =ᵐ[(envLaw ρ π).map (frestrictLe n)] envStep ρ π' n := by
    filter_upwards [hnext n] with h hh
    ext s hs
    rw [envStep_def, envStep_def, Kernel.compProd_apply hs, Kernel.compProd_apply hs, hh]
  rw [envLaw_def, Kernel.trajMeasure_congr hstep, envLaw_def, hfirst]

end Law

section Round

/-! ### The arm and reward of one round -/

variable [MeasurableSingletonClass ι] (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]
  (π : Policy ι)

/-- On the arm `a`, the law of the arm and reward of round `t` is the reward law `ρ t a` on the
fibre over `a`, weighted by the probability that round `t` plays `a`. -/
theorem restrict_map_eval_envLaw (t : ℕ) (a : ι) :
    ((envLaw ρ π).map (fun ω ↦ ω t)).restrict (Prod.fst ⁻¹' {a}) =
      envLaw ρ π ((fun ω ↦ (ω t).1) ⁻¹' {a}) • (ρ t a).map (Prod.mk a) := by
  rw [envLaw_map_eval, ← Set.prod_univ,
    ← Measure.compProd_restrict_left _ _ (measurableSet_singleton a),
    Measure.restrict_singleton_compProd,
    Measure.map_apply (by fun_prop) (measurableSet_singleton a)]

omit [MeasurableSingletonClass ι] in
/-- If round `t` plays the arm `a` almost surely, its reward has the law `ρ t a`. -/
theorem envLaw_map_reward_of_ae_arm_eq {t : ℕ} {a : ι}
    (h : ∀ᵐ ω ∂envLaw ρ π, (ω t).1 = a) :
    (envLaw ρ π).map (fun ω ↦ (ω t).2) = ρ t a := by
  have harm : (envLaw ρ π).map (fun ω ↦ (ω t).1) = Measure.dirac a := by
    rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]
  rw [envLaw_map_reward, harm, Measure.dirac_bind (ρ t).measurable]

variable {E : Type*} {t : ℕ}

section Arm

variable [DecidableEq ι] {a : ι}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The value `f` of the reward of round `t` on the event that round `t` plays the arm `a` is the
indicator of the fibre over `a`, evaluated at round `t`. -/
private theorem ite_arm_eq_indicator_comp [Zero E] (f : ℝ → E) :
    (fun ω : ℕ → ι × ℝ ↦ if (ω t).1 = a then f (ω t).2 else 0) =
      (Prod.fst ⁻¹' {a}).indicator (f ∘ Prod.snd) ∘ (fun ω ↦ ω t) := by
  ext ω
  by_cases hω : (ω t).1 = a <;> simp [hω]

/-- If `f` is integrable for the reward law `ρ t a`, then `f` of the reward of round `t`, on the
event that round `t` plays the arm `a`, is integrable for the law of the interaction. -/
theorem integrable_ite_arm [TopologicalSpace E] [ESeminormedAddMonoid E] {f : ℝ → E}
    (hf : Integrable f (ρ t a)) :
    Integrable (fun ω ↦ if (ω t).1 = a then f (ω t).2 else 0) (envLaw ρ π) := by
  have h : Integrable ((Prod.fst ⁻¹' {a}).indicator (f ∘ Prod.snd))
      ((envLaw ρ π).map (fun ω ↦ ω t)) := by
    rw [integrable_indicator_iff (measurable_fst (measurableSet_singleton a)), IntegrableOn,
      restrict_map_eval_envLaw]
    refine Integrable.smul_measure ?_ (measure_ne_top _ _)
    rwa [(measurableEmbedding_prodMk_left a).integrable_map_iff, Function.comp_assoc,
      Prod.snd_comp_mk, Function.comp_id]
  rw [ite_arm_eq_indicator_comp]
  exact h.comp_measurable (measurable_pi_apply t)

/-- The expectation of `f` of the reward of round `t` on the event that round `t` plays the arm `a`
is the probability of the event times the integral of `f` for the reward law `ρ t a`. -/
theorem integral_ite_arm [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f (ρ t a)) :
    ∫ ω, (if (ω t).1 = a then f (ω t).2 else 0) ∂envLaw ρ π =
      (envLaw ρ π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) • ∫ x, f x ∂ρ t a := by
  have hs : MeasurableSet (Prod.fst ⁻¹' {a} : Set (ι × ℝ)) :=
    measurable_fst (measurableSet_singleton a)
  have hm : AEStronglyMeasurable ((Prod.fst ⁻¹' {a}).indicator (f ∘ Prod.snd))
      ((envLaw ρ π).map (fun ω ↦ ω t)) := by
    rw [aestronglyMeasurable_indicator_iff hs, restrict_map_eval_envLaw]
    refine AEStronglyMeasurable.smul_measure ?_ _
    rwa [(measurableEmbedding_prodMk_left a).aestronglyMeasurable_map_iff, Function.comp_assoc,
      Prod.snd_comp_mk, Function.comp_id]
  rw [ite_arm_eq_indicator_comp, Function.comp_def ((Prod.fst ⁻¹' {a}).indicator _),
    ← integral_map (measurable_pi_apply t).aemeasurable hm,
    integral_indicator hs, restrict_map_eval_envLaw, integral_smul_measure,
    (measurableEmbedding_prodMk_left a).integral_map, measureReal_def]
  rfl

end Arm

/-- With finitely many arms, a function `F` of the arm and reward of round `t` is integrable for
the law of the interaction if each `F a` is integrable for the reward law `ρ t a`. -/
theorem integrable_arm_reward [TopologicalSpace E] [ESeminormedAddCommMonoid E] [ContinuousAdd E]
    [Finite ι] {F : ι → ℝ → E} (hF : ∀ a, Integrable (F a) (ρ t a)) :
    Integrable (fun ω ↦ F (ω t).1 (ω t).2) (envLaw ρ π) := by
  classical
  cases nonempty_fintype ι
  refine (integrable_finsetSum univ fun a _ ↦ integrable_ite_arm ρ π (hF a)).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp

/-- With finitely many arms, if each `F a` is integrable for the reward law `ρ t a`, the
expectation of a function `F` of the arm and reward of round `t` is the sum over the arms `a` of
the probability that round `t` plays `a` times the integral of `F a` for the reward law `ρ t a`. -/
theorem integral_arm_reward [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {F : ι → ℝ → E}
    (hF : ∀ a, Integrable (F a) (ρ t a)) :
    ∫ ω, F (ω t).1 (ω t).2 ∂envLaw ρ π =
      ∑ a, (envLaw ρ π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) • ∫ x, F a x ∂ρ t a := by
  classical
  have h (ω : ℕ → ι × ℝ) : F (ω t).1 (ω t).2 = ∑ a, if (ω t).1 = a then F a (ω t).2 else 0 := by
    simp
  simp_rw [h]
  rw [integral_finsetSum _ fun a _ ↦ integrable_ite_arm ρ π (hF a)]
  exact sum_congr rfl fun a _ ↦ integral_ite_arm ρ π (hF a).aestronglyMeasurable

end Round

namespace Policy

/-- The policy `π` plays in the sets `S`: its arm of round `0` lies in `S 0 ω`, and its arm of
round `n + 1` after the history `frestrictLe n ω` lies in `S (n + 1) ω`, with probability one, for
every trajectory `ω`. The condition is imposed at every history, whether or not the interaction
reaches it. -/
def PlaysIn (π : Policy ι) (S : ℕ → (ℕ → ι × ℝ) → Set ι) : Prop :=
  (∀ ω, π.first (S 0 ω) = 1) ∧ ∀ n ω, π.next n (frestrictLe n ω) (S (n + 1) ω) = 1

/-- Unfolding `Policy.PlaysIn`. -/
theorem playsIn_iff {π : Policy ι} {S : ℕ → (ℕ → ι × ℝ) → Set ι} :
    π.PlaysIn S ↔
      (∀ ω, π.first (S 0 ω) = 1) ∧ ∀ n ω, π.next n (frestrictLe n ω) (S (n + 1) ω) = 1 :=
  Iff.rfl

/-- A policy that plays in the sets `S` plays in any larger sets. -/
theorem PlaysIn.mono {π : Policy ι} {S S' : ℕ → (ℕ → ι × ℝ) → Set ι} (hπ : π.PlaysIn S)
    (hSS' : ∀ t ω, S t ω ⊆ S' t ω) : π.PlaysIn S' := by
  have h {μ : Measure ι} [IsProbabilityMeasure μ] {s s' : Set ι} (hs : μ s = 1) (hss' : s ⊆ s') :
      μ s' = 1 :=
    le_antisymm prob_le_one (hs ▸ measure_mono hss')
  exact ⟨fun ω ↦ h (hπ.1 ω) (hSS' 0 ω), fun n ω ↦ h (hπ.2 n ω) (hSS' (n + 1) ω)⟩

/-- The deterministic policy that plays `a₀` in round `0` and `f n` of the history through round
`n` in round `n + 1`. -/
def deterministic (a₀ : ι) (f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι)
    (hf : ∀ n, Measurable (f n)) : Policy ι where
  first := Measure.dirac a₀
  next n := Kernel.deterministic (f n) (hf n)
  isProbabilityMeasure_first := inferInstance
  isMarkovKernel_next _ := inferInstance

variable {a₀ : ι} {f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι} {hf : ∀ n, Measurable (f n)}

/-- The law of the first arm of a deterministic policy is the point mass at `a₀`. -/
@[simp]
theorem deterministic_first : (deterministic a₀ f hf).first = Measure.dirac a₀ := (rfl)

/-- The kernel of round `n + 1` of a deterministic policy is the deterministic kernel of `f n`. -/
@[simp]
theorem deterministic_next (n : ℕ) :
    (deterministic a₀ f hf).next n = Kernel.deterministic (f n) (hf n) := (rfl)

/-- A deterministic policy plays in every family of sets containing its choices. -/
theorem deterministic_playsIn {S : ℕ → (ℕ → ι × ℝ) → Set ι} (h₀ : ∀ ω, a₀ ∈ S 0 ω)
    (hsucc : ∀ n ω, f n (frestrictLe n ω) ∈ S (n + 1) ω) : (deterministic a₀ f hf).PlaysIn S :=
  ⟨fun ω ↦ by simp [Measure.dirac_apply_of_mem (h₀ ω)],
    fun n ω ↦ by simp [Kernel.deterministic_apply, Measure.dirac_apply_of_mem (hsucc n ω)]⟩

/-- With measurable singletons, a deterministic policy plays in the sets `S` exactly when they
contain its choices. -/
theorem deterministic_playsIn_iff [MeasurableSingletonClass ι] {S : ℕ → (ℕ → ι × ℝ) → Set ι} :
    (deterministic a₀ f hf).PlaysIn S ↔
      (∀ ω, a₀ ∈ S 0 ω) ∧ ∀ n ω, f n (frestrictLe n ω) ∈ S (n + 1) ω := by
  refine ⟨fun h ↦ ⟨fun ω ↦ ?_, fun n ω ↦ ?_⟩, fun h ↦ deterministic_playsIn h.1 h.2⟩
  · by_contra hω
    simpa [Measure.dirac_apply, hω] using h.1 ω
  · by_contra hω
    simpa [Kernel.deterministic_apply, Measure.dirac_apply, hω] using h.2 n ω

/-- For countably many arms, some deterministic policy plays in the sets `S` if every `S t ω` is
nonempty, is determined by the rounds before `t`, and contains each arm on a measurable set of
trajectories. -/
theorem exists_playsIn [Countable ι] [Nonempty ι] {S : ℕ → (ℕ → ι × ℝ) → Set ι}
    (hne : ∀ t ω, (S t ω).Nonempty)
    (hdep : ∀ t, DependsOn (S t) (Set.Iio t)) (hmeas : ∀ t a, MeasurableSet {ω | a ∈ S t ω}) :
    ∃ (a₀ : ι) (f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι) (hf : ∀ n, Measurable (f n)),
      (deterministic a₀ f hf).PlaysIn S := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨ω₀⟩ : Nonempty (ℕ → ι × ℝ) := inferInstance
  -- In each round play the first arm of `S t ω` in the enumeration `e` of the arms.
  have hw (t : ℕ) (ω : ℕ → ι × ℝ) : ∃ k, e k ∈ S t ω :=
    (hne t ω).elim fun a ha ↦ (he a).elim fun k hk ↦ ⟨k, hk ▸ ha⟩
  let g (t : ℕ) (ω : ℕ → ι × ℝ) : ι := e (Nat.find (hw t ω))
  have hg (t : ℕ) : Measurable (g t) :=
    Measurable.find (f := fun k _ ↦ e k) (fun _ ↦ measurable_const) (fun k ↦ hmeas t (e k))
      (hw t)
  have hgS (t : ℕ) (ω : ℕ → ι × ℝ) : g t ω ∈ S t ω := Nat.find_spec (hw t ω)
  refine ⟨g 0 ω₀, fun n h ↦ g (n + 1) (Function.updateFinset ω₀ (Iic n) h),
    fun n ↦ (hg (n + 1)).comp measurable_updateFinset, deterministic_playsIn
    (fun ω ↦ ?_) (fun n ω ↦ ?_)⟩
  · have h : S 0 ω₀ = S 0 ω := hdep 0 fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    exact h ▸ hgS 0 ω₀
  · have h : S (n + 1) (Function.updateFinset ω₀ (Iic n) (frestrictLe n ω)) = S (n + 1) ω :=
      hdep (n + 1) fun i hi ↦ by
        simp [Function.updateFinset_def, Nat.lt_succ_iff.1 (Set.mem_Iio.1 hi)]
    exact h ▸ hgS _ _

/-- The constant policy at the arm `a`: it plays `a` in every round, whatever the history. -/
def const (a : ι) : Policy ι :=
  deterministic a (fun _ _ ↦ a) fun _ ↦ measurable_const

/-- The law of the first arm of the constant policy at `a` is the point mass at `a`. -/
@[simp]
theorem const_first (a : ι) : (const a).first = Measure.dirac a := (rfl)

/-- Every kernel of the constant policy at `a` is the constant kernel of the point mass at `a`. -/
@[simp]
theorem const_next (a : ι) (n : ℕ) : (const a).next n = Kernel.const _ (Measure.dirac a) := by
  ext h : 1
  simp [const, Kernel.deterministic_apply]

/-- The constant policy at `a` plays in the singletons `{a}`. -/
theorem const_playsIn (a : ι) : (const a).PlaysIn fun _ _ ↦ {a} :=
  deterministic_playsIn (fun _ ↦ rfl) fun _ _ ↦ rfl

end Policy

/-- Under the constant policy at `a`, almost surely every round plays `a`. -/
theorem ae_forall_arm_eq_const [MeasurableSingletonClass ι] (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] (a : ι) :
    ∀ᵐ ω ∂(envLaw ρ (Policy.const a)), ∀ t, (ω t).1 = a := by
  -- In every round the arm has law `Measure.dirac a`.
  have hlaw (t : ℕ) : (envLaw ρ (Policy.const a)).map (fun ω ↦ (ω t).1) = Measure.dirac a := by
    cases t with
    | zero => simp
    | succ n =>
      have h := congrArg Measure.snd (envLaw_map_history_arm_succ ρ (Policy.const a) n)
      rwa [Measure.snd_map_prodMk (by fun_prop) (by fun_prop), Policy.const_next,
        Measure.compProd_const, Measure.snd_prod] at h
  exact ae_all_iff.2 fun t ↦ HasLaw.ae_eq_of_dirac
    ⟨(measurable_fst.comp (measurable_pi_apply t)).aemeasurable, hlaw t⟩

variable [Countable ι] [MeasurableSingletonClass ι]

/-- If the policy `π` plays in the sets `S` then, almost surely for the law of its interaction with
any environment, the arm of every round `t` lies in `S t ω`. No measurability of `S` is needed. -/
theorem ae_forall_mem_of_playsIn (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] {π : Policy ι}
    {S : ℕ → (ℕ → ι × ℝ) → Set ι} (hπ : π.PlaysIn S) :
    ∀ᵐ ω ∂(envLaw ρ π), ∀ t, (ω t).1 ∈ S t ω := by
  -- In each round the arm played is almost surely an atom of the policy's law at the history,
  -- and an atom lies in every set of full mass, all sets of arms being measurable.
  have hmem {μ : Measure ι} [IsProbabilityMeasure μ] {s : Set ι} {a : ι} (hs : μ s = 1)
      (ha : μ {a} ≠ 0) : a ∈ s :=
    ae_iff_of_countable.1 ((mem_ae_iff_prob_eq_one (Set.to_countable s).measurableSet).2 hs) a ha
  refine ae_all_iff.2 fun t ↦ ?_
  cases t with
  | zero =>
    have h : ∀ᵐ a ∂(envLaw ρ π).map (fun ω ↦ (ω 0).1), π.first {a} ≠ 0 := by
      rw [envLaw_map_arm_zero]
      exact ae_iff_of_countable.2 fun _ ↦ id
    filter_upwards [ae_of_ae_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable h]
      with ω hω
    exact hmem (hπ.1 ω) hω
  | succ n =>
    have h := Measure.ae_compProd_measure_singleton_ne_zero
      ((envLaw ρ π).map (frestrictLe n)) (π.next n)
    rw [← envLaw_map_history_arm_succ ρ π n] at h
    filter_upwards [ae_of_ae_map (by fun_prop) h] with ω hω
    exact hmem (hπ.2 n ω) hω

end TauCeti.Bandit
