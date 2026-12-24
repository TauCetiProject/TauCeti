/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.Bandit.Policy

/-!
# Checks for bandit policies, their sets of play and the congruence of their laws

Every policy plays in the full sets and none plays in the empty sets.

The law of the interaction sees the kernels of a policy only at the histories it reaches. If the
first arm is `a₀` almost surely, two policies with the same first law and the same later kernels,
whose kernels of round `1` differ only at histories with another first arm, have the same law. If
instead their kernels of round `1` differ at the history with first arm `a₀` and reward `x`, agree
at almost every other history with first arm `a₀`, and the environment gives `x` positive mass at
`a₀`, the laws of the arm of round `1` differ.

## The hypotheses of `ae_forall_mem_of_playsIn`

If a bandit policy `π` plays in the sets `S` (`TauCeti.Bandit.Policy.PlaysIn`), then for a
countable arm space with measurable singletons the arm of every round lies in its set almost
surely (`TauCeti.Bandit.ae_forall_mem_of_playsIn`). These examples show that neither hypothesis on
the arm space can be dropped.

* *Countability.* If the law of the first arm gives mass zero to every singleton, for instance
  the uniform law on `[0, 1] ⊆ ℝ`, then the policy plays in the sets `S` whose round-`0` set is
  every arm except the arm `(ω 0).1` of the trajectory itself, and whose later sets are
  everything; but the arm of round `0` lies outside `S 0 ω` for every trajectory `ω`.
* *Measurable singletons.* If the arms carry the trivial σ-algebra `⊥`, every nonempty set of arms
  has full measure for every probability measure, so there is only one policy and it plays in
  `S t ω = {a}` for every arm `a`. Yet a measurable set of trajectories cannot see the arms, so
  for any second arm `b` the event that the arm of round `0` is `b` has outer measure one, and
  the arms are not almost surely equal to `a`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Definition 4.7 and Section 4.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

namespace TauCeti.Examples.BanditPlaysIn

open Finset TauCeti.Bandit

/-! ### The full and the empty sets -/

section PlaysIn

variable {ι : Type*} [MeasurableSpace ι]

/-- Every policy plays in the full sets. -/
example (π : Policy ι) : π.PlaysIn fun _ _ ↦ Set.univ :=
  Policy.playsIn_iff.2 ⟨fun _ ↦ measure_univ, fun _ _ ↦ measure_univ⟩

/-- No policy plays in the empty sets, because its first law gives `∅` mass `0`. -/
example (π : Policy ι) : ¬ π.PlaysIn fun _ _ ↦ ∅ := by
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure π.first
  intro h
  simpa using (Policy.playsIn_iff.1 h).1 fun _ ↦ (a, 0)

end PlaysIn

/-! ### Congruence of the law of the interaction -/

section Congr

variable {ι : Type*} [MeasurableSpace ι] (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]

/-- The history through round `0` with arm `a` and reward `x`. -/
abbrev historyZero (a : ι) (x : ℝ) : (_ : Iic 0) → ι × ℝ := fun _ ↦ (a, x)

/-- If the first arm is `a₀`, two policies whose kernels of round `1` agree at every history with
first arm `a₀`, and whose later kernels agree, have the same law of the interaction. -/
theorem envLaw_eq_of_first_eq_dirac {π π' : Policy ι} {a₀ : ι} (ha₀ : MeasurableSet {a₀})
    (hfirst : π.first = π'.first) (hπ : π.first = Measure.dirac a₀)
    (hzero : ∀ h : (_ : Iic 0) → ι × ℝ, (h ⟨0, mem_Iic.2 le_rfl⟩).1 = a₀ →
      π.next 0 h = π'.next 0 h)
    (hsucc : ∀ n, π.next (n + 1) = π'.next (n + 1)) :
    envLaw ρ π = envLaw ρ π' := by
  refine envLaw_congr ρ hfirst fun n ↦ ?_
  cases n with
  | succ n => exact .of_forall fun h ↦ by rw [hsucc]
  | zero =>
    have hA : ∀ᵐ ω ∂envLaw ρ π, (ω 0).1 = a₀ := by
      have h : ∀ᵐ a ∂(envLaw ρ π).map (fun ω ↦ (ω 0).1), a = a₀ := by
        rw [envLaw_map_arm_zero, hπ, ae_dirac_eq' ha₀]
        exact Filter.eventually_pure.2 rfl
      exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable h
    have hmeas : MeasurableSet {h : (_ : Iic 0) → ι × ℝ | (h ⟨0, mem_Iic.2 le_rfl⟩).1 = a₀} :=
      (measurable_fst.comp (measurable_pi_apply _)) ha₀
    filter_upwards [(ae_map_iff (by fun_prop) hmeas).2 (by simpa only [frestrictLe_apply] using hA)]
      with h hh
    exact hzero h hh

/-- If the first arm is `a₀`, the law of the arm of round `1` is the average over the reward `x`
of round `0` of the policy's kernel at the history `historyZero a₀ x`. -/
theorem envLaw_map_arm_one_apply {π : Policy ι} {a₀ : ι} (hπ : π.first = Measure.dirac a₀)
    {s : Set ι} (hs : MeasurableSet s) :
    (envLaw ρ π).map (fun ω ↦ (ω 1).1) s = ∫⁻ x, π.next 0 (historyZero a₀ x) s ∂ρ 0 a₀ := by
  have hind : Measurable fun p : ι × ℝ ↦ s.indicator (1 : ι → ℝ≥0∞) p.1 :=
    (measurable_one.indicator hs).comp measurable_fst
  have hhist (ω : ℕ → ι × ℝ) : frestrictLe 0 ω = fun _ ↦ ω 0 := by
    rw [eq_const_of_subsingleton (frestrictLe 0 ω) ⟨0, mem_Iic.2 le_rfl⟩, frestrictLe_apply]
    rfl
  have hker : Measurable fun p : ι × ℝ ↦ π.next 0 (fun _ ↦ p) s :=
    (Kernel.measurable_coe _ hs).comp (by fun_prop)
  calc (envLaw ρ π).map (fun ω ↦ (ω 1).1) s
      = ∫⁻ ω, s.indicator 1 (ω (0 + 1)).1 ∂envLaw ρ π := by
        rw [← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) (by fun_prop)]
    _ = ∫⁻ ω, π.next 0 (fun _ ↦ ω 0) s ∂envLaw ρ π := by
        rw [lintegral_envLaw_succ ρ π 0 (f := fun _ p ↦ s.indicator 1 p.1)
          (hind.comp measurable_snd)]
        simp [lintegral_indicator_one hs, hhist]
    _ = ∫⁻ x, π.next 0 (historyZero a₀ x) s ∂ρ 0 a₀ := by
        rw [lintegral_envLaw_zero ρ π hker, hπ,
          lintegral_dirac' _ hker.lintegral_kernel_prod_right']

/-- If the first arm is `a₀`, and two policies' kernels of round `1` differ at the history with
first arm `a₀` and reward `x` but agree at the history with first arm `a₀` and reward `y` for
almost every other reward `y`, then the laws of the arm of round `1` differ as soon as the reward
of round `0` at `a₀` takes the value `x` with positive probability. -/
theorem envLaw_map_arm_one_ne {π π' : Policy ι} {a₀ : ι} {x : ℝ} (hfirst : π.first = π'.first)
    (hπ : π.first = Measure.dirac a₀)
    (hne : π.next 0 (historyZero a₀ x) ≠ π'.next 0 (historyZero a₀ x))
    (heq : ∀ᵐ y ∂ρ 0 a₀, y ≠ x → π.next 0 (historyZero a₀ y) = π'.next 0 (historyZero a₀ y))
    (hx : ρ 0 a₀ {x} ≠ 0) :
    (envLaw ρ π).map (fun ω ↦ (ω 1).1) ≠ (envLaw ρ π').map (fun ω ↦ (ω 1).1) := by
  intro hlaw
  refine hne (Measure.ext fun s hs ↦ ?_)
  have hint := congrArg (· s) hlaw
  simp only [envLaw_map_arm_one_apply ρ hπ hs, envLaw_map_arm_one_apply ρ (hfirst ▸ hπ) hs] at hint
  -- Split both integrals into the atom `{x}` and its complement, where the kernels agree.
  have hoff : ∫⁻ y in {x}ᶜ, π.next 0 (historyZero a₀ y) s ∂ρ 0 a₀ =
      ∫⁻ y in {x}ᶜ, π'.next 0 (historyZero a₀ y) s ∂ρ 0 a₀ :=
    setLIntegral_congr_fun_ae (measurableSet_singleton x).compl <|
      heq.mono fun y hy hyx ↦ by rw [hy hyx]
  have hfin : ∫⁻ y in {x}ᶜ, π.next 0 (historyZero a₀ y) s ∂ρ 0 a₀ ≠ ∞ :=
    ((setLIntegral_mono measurable_const fun _ _ ↦ prob_le_one).trans_lt
      (by simp)).ne
  rw [← lintegral_add_compl _ (measurableSet_singleton x),
    ← lintegral_add_compl (fun y ↦ π'.next 0 (historyZero a₀ y) s) (measurableSet_singleton x),
    hoff, ENNReal.add_left_inj (hoff ▸ hfin), lintegral_singleton, lintegral_singleton] at hint
  exact (ENNReal.mul_left_inj hx (measure_ne_top _ _)).1 hint

end Congr

end TauCeti.Examples.BanditPlaysIn

namespace TauCeti.Examples.PlaysIn

open Set TauCeti.Bandit

variable {ι : Type*}

/-! ### Countability of the arms is needed -/

section NullSingleton

/-- The sets in which round `0` must avoid the arm `(ω 0).1` of the trajectory itself, while every
later round may play any arm. -/
def avoidFirstArm (t : ℕ) (ω : ℕ → ι × ℝ) : Set ι :=
  if t = 0 then {(ω 0).1}ᶜ else univ

@[simp]
theorem avoidFirstArm_zero (ω : ℕ → ι × ℝ) : avoidFirstArm 0 ω = {(ω 0).1}ᶜ := by
  simp [avoidFirstArm]

@[simp]
theorem avoidFirstArm_succ (n : ℕ) (ω : ℕ → ι × ℝ) : avoidFirstArm (n + 1) ω = univ := by
  simp [avoidFirstArm]

variable [MeasurableSpace ι]

/-- A policy whose first arm gives mass zero to every singleton plays in `avoidFirstArm`. -/
theorem playsIn_avoidFirstArm (π : Policy ι) [NullSingletonClass π.first] :
    π.PlaysIn avoidFirstArm := by
  refine Policy.playsIn_iff.2 ⟨fun ω ↦ ?_, fun n ω ↦ by simp⟩
  rw [avoidFirstArm_zero]
  exact (prob_compl_eq_one_iff₀ (.of_null (measure_singleton _))).2 (measure_singleton _)

/-- The arm of round `0` never lies in its set `avoidFirstArm 0 ω`, so under no policy and no
environment do the arms lie in their sets `avoidFirstArm t ω` almost surely. -/
theorem not_ae_forall_mem_avoidFirstArm (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]
    (π : Policy ι) : ¬ ∀ᵐ ω ∂(envLaw ρ π), ∀ t, (ω t).1 ∈ avoidFirstArm t ω := by
  intro h
  obtain ⟨ω, hω⟩ := h.exists
  simpa using hω 0

/-- The policy on real arms whose first arm is uniform on `[0, 1]` and which plays the arm `0` in
every later round. -/
def uniformFirst : Policy ℝ where
  first := volume.restrict (Icc 0 1)
  next _ := Kernel.const _ (Measure.dirac 0)
  isProbabilityMeasure_first := ⟨by simp⟩
  isMarkovKernel_next _ := inferInstance

@[simp]
theorem uniformFirst_first : uniformFirst.first = volume.restrict (Icc 0 1) := (rfl)

@[simp]
theorem uniformFirst_next (n : ℕ) : uniformFirst.next n = Kernel.const _ (Measure.dirac 0) :=
  (rfl)

instance : NullSingletonClass uniformFirst.first := by
  rw [uniformFirst_first]; infer_instance

-- For real arms and the uniform first arm, every set `avoidFirstArm 0 ω` has probability one
-- under the law of the first arm, but the arm of round `0` lies outside it for every trajectory:
-- `ae_forall_mem_of_playsIn` fails for the uncountable arm space `ℝ`.
example (ρ : ℕ → Kernel ℝ ℝ) [∀ t, IsMarkovKernel (ρ t)] :
    uniformFirst.PlaysIn avoidFirstArm ∧
      (∀ ω : ℕ → ℝ × ℝ, (ω 0).1 ∉ avoidFirstArm 0 ω) ∧
      ¬ ∀ᵐ ω ∂(envLaw ρ uniformFirst), ∀ t, (ω t).1 ∈ avoidFirstArm t ω :=
  ⟨playsIn_avoidFirstArm _, fun ω ↦ by simp, not_ae_forall_mem_avoidFirstArm ρ _⟩

end NullSingleton

/-! ### Measurable singletons are needed -/

section Trivial

variable [m : MeasurableSpace ι]

/-- For the trivial σ-algebra on the arms there is at most one policy: its laws are probability
measures, and these agree on the only measurable sets `∅` and `univ`. -/
theorem subsingleton_policy (hm : m = ⊥) : Subsingleton (Policy ι) :=
  ⟨fun _ _ ↦ Policy.ext (Measure.ext_of_measurableSpace_eq_bot hm (by simp)) fun _ ↦
    Kernel.ext fun _ ↦ Measure.ext_of_measurableSpace_eq_bot hm (by simp)⟩

/-- For the trivial σ-algebra on the arms, every policy plays in the constant sets `{a}`: there is
only one policy, so it is the deterministic policy that always plays `a`. -/
theorem playsIn_singleton_of_eq_bot (hm : m = ⊥) (π : Policy ι) (a : ι) :
    π.PlaysIn fun _ _ ↦ {a} := by
  have := subsingleton_policy hm
  rw [Subsingleton.elim π (Policy.deterministic a (fun _ _ ↦ a) fun _ ↦ measurable_const)]
  exact Policy.deterministic_playsIn (fun _ ↦ rfl) fun _ _ ↦ rfl

/-- For the trivial σ-algebra on the arms, a measurable set of trajectories cannot distinguish two
trajectories with the same rewards. -/
theorem mem_of_measurableSet_of_forall_snd_eq (hm : m = ⊥) {T : Set (ℕ → ι × ℝ)}
    (hT : MeasurableSet T) {ω ω' : ℕ → ι × ℝ} (h : ∀ n, (ω n).2 = (ω' n).2) (hω : ω ∈ T) :
    ω' ∈ T := by
  -- The section of a measurable set of arm-reward pairs at a reward is measurable for `⊥`, hence
  -- empty or everything, so the set cannot tell arms apart.
  refine (mem_measurableSet_pi_iff_of_forall_mem_iff (fun n s hs ↦ ?_) hT).1 hω
  have hs' := hs.preimage (measurable_prodMk_right (y := (ω' n).2))
  rw [hm] at hs'
  rw [← Prod.mk.eta (p := ω n), h n]
  rcases MeasurableSpace.measurableSet_bot_iff.1 hs' with h | h <;> simp_all [Set.ext_iff]

/-- For the trivial σ-algebra on the arms, the event that the arm of round `t` is `b` has the mass
of the whole space for every measure on trajectories: its only measurable superset is
everything. -/
theorem measure_arm_eq_of_eq_bot (hm : m = ⊥) (μ : Measure (ℕ → ι × ℝ)) (t : ℕ) (b : ι) :
    μ {ω | (ω t).1 = b} = μ univ := by
  have huniv : toMeasurable μ {ω | (ω t).1 = b} = univ := by
    refine eq_univ_of_forall fun ω ↦ ?_
    refine mem_of_measurableSet_of_forall_snd_eq hm (measurableSet_toMeasurable _ _)
      (ω := Function.update ω t (b, (ω t).2)) (fun n ↦ ?_) (subset_toMeasurable _ _ ?_)
    · rcases eq_or_ne n t with rfl | hn <;> simp [Function.update_of_ne, *]
    · simp
  rw [← measure_toMeasurable, huniv]

/-- For the trivial σ-algebra on the arms and two distinct arms `a ≠ b`, the arm of round `0` of
the interaction of any policy with any environment is not almost surely `a`. -/
theorem not_ae_arm_zero_eq_of_eq_bot (hm : m = ⊥) (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] (π : Policy ι) {a b : ι} (hab : a ≠ b) :
    ¬ ∀ᵐ ω ∂(envLaw ρ π), (ω 0).1 = a := by
  intro h
  have hsub : {ω : ℕ → ι × ℝ | (ω 0).1 = b} ⊆ {ω | ¬ (ω 0).1 = a} :=
    fun ω hω h' ↦ hab (h'.symm.trans hω)
  have h0 : envLaw ρ π {ω | (ω 0).1 = b} = 0 := measure_mono_null hsub (ae_iff.1 h)
  simp [measure_arm_eq_of_eq_bot hm] at h0

/-- For the trivial σ-algebra on the arms and two distinct arms `a ≠ b`, the arms of the
interaction of any policy with any environment are not almost surely equal to `a`, although
every policy plays in the sets `{a}`. -/
theorem not_ae_forall_mem_singleton_of_eq_bot (hm : m = ⊥) (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] (π : Policy ι) {a b : ι} (hab : a ≠ b) :
    ¬ ∀ᵐ ω ∂(envLaw ρ π), ∀ t, (ω t).1 ∈ ({a} : Set ι) :=
  fun h ↦ not_ae_arm_zero_eq_of_eq_bot hm ρ π hab (h.mono fun _ hω ↦ hω 0)

-- Two arms with the trivial σ-algebra: there is exactly one policy, every policy plays in the
-- sets `S t ω = {false}`, and yet the arm of round `0` is not almost surely `false`:
-- `ae_forall_mem_of_playsIn` fails without measurable singletons.
example [m : MeasurableSpace Bool] (hm : m = ⊥) (ρ : ℕ → Kernel Bool ℝ)
    [∀ t, IsMarkovKernel (ρ t)] (π : Policy Bool) :
    Subsingleton (Policy Bool) ∧ π.first {false} = 1 ∧ (π.PlaysIn fun _ _ ↦ {false}) ∧
      envLaw ρ π {ω | (ω 0).1 = true} = 1 ∧
      ¬ ∀ᵐ ω ∂(envLaw ρ π), ∀ t, (ω t).1 ∈ ({false} : Set Bool) :=
  ⟨subsingleton_policy hm,
    (Policy.playsIn_iff.1 (playsIn_singleton_of_eq_bot hm π false)).1 fun _ ↦ (false, 0),
    playsIn_singleton_of_eq_bot hm π false, by simp [measure_arm_eq_of_eq_bot hm],
    not_ae_forall_mem_singleton_of_eq_bot hm ρ π Bool.false_ne_true⟩

end Trivial

end TauCeti.Examples.PlaysIn
