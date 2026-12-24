/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Policy

/-!
# Checks for bandit policies, their sets of play and the congruence of their laws

Every policy plays in the full sets and none plays in the empty sets.

The law of the interaction sees the kernels of a policy only at the histories it reaches. If the
first arm is `a₀` almost surely, two policies whose kernels of round `1` differ only at histories
with another first arm have the same law. If instead they differ at the single history with first
arm `a₀` and reward `x`, and the environment gives `x` positive mass at `a₀`, the laws of the arm
of round `1` differ.

Both hypotheses of `TauCeti.Bandit.ae_forall_mem_of_playsIn` are needed.

* Countability: a policy whose first law has no point masses, such as the uniform law on
  `[0, 1]` on the arms `ℝ`, plays in the sets `S 0 ω = {(ω 0).1}ᶜ` of all arms except the one
  actually played in round `0`.
* Measurable singletons: when the arms carry the trivial `σ`-algebra `⊥` there is only one policy.
  It plays in `{a}` for every arm `a`, since the outer measure of a nonempty set is `1`. A
  measurable set of trajectories cannot tell arms apart, so the trajectories whose first arm is
  not `a` have outer measure `1` when there is a second arm.

See T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Definition 4.7 and Section 4.6.
-/

public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples.BanditPlaysIn

open TauCeti.Bandit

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

section Congr

variable {ι : Type*} [MeasurableSpace ι] (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]

/-- The history through round `0` with arm `a` and reward `x`. -/
abbrev historyZero (a : ι) (x : ℝ) : (_ : Iic 0) → ι × ℝ := fun _ ↦ (a, x)

/-- If the first arm is `a₀`, two policies whose kernels of round `1` agree at every history with
first arm `a₀`, and whose later kernels agree, have the same law of the interaction. -/
theorem envLaw_eq_of_first_eq_dirac [MeasurableSingletonClass ι] {π π' : Policy ι} {a₀ : ι}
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
        rw [envLaw_map_arm_zero, hπ, ae_dirac_eq]
        exact Filter.eventually_pure.2 rfl
      exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable h
    have hmeas : MeasurableSet {h : (_ : Iic 0) → ι × ℝ | (h ⟨0, mem_Iic.2 le_rfl⟩).1 = a₀} :=
      (measurable_fst.comp (measurable_pi_apply _)) (measurableSet_singleton a₀)
    filter_upwards [(ae_map_iff (by fun_prop) hmeas).2 hA] with h hh
    exact hzero h hh

/-- If the first arm is `a₀`, the law of the arm of round `1` is the average over the reward `x`
of round `0` of the policy's kernel at the history `historyZero a₀ x`. -/
theorem map_arm_one_envLaw_apply {π : Policy ι} {a₀ : ι} (hπ : π.first = Measure.dirac a₀)
    {s : Set ι} (hs : MeasurableSet s) :
    (envLaw ρ π).map (fun ω ↦ (ω 1).1) s = ∫⁻ x, π.next 0 (historyZero a₀ x) s ∂ρ 0 a₀ := by
  have hind : Measurable fun p : ι × ℝ ↦ s.indicator (1 : ι → ℝ≥0∞) p.1 :=
    (measurable_one.indicator hs).comp measurable_fst
  have hhist (ω : ℕ → ι × ℝ) : frestrictLe 0 ω = fun _ ↦ ω 0 := by
    ext i : 1
    rw [Subsingleton.elim i ⟨0, mem_Iic.2 le_rfl⟩, frestrictLe_apply]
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
first arm `a₀` and reward `x` but agree at every other history, then the laws of the arm of round
`1` differ as soon as the reward of round `0` at `a₀` takes the value `x` with positive
probability. -/
theorem map_arm_one_envLaw_ne {π π' : Policy ι} {a₀ : ι} {x : ℝ} (hfirst : π.first = π'.first)
    (hπ : π.first = Measure.dirac a₀)
    (hne : π.next 0 (historyZero a₀ x) ≠ π'.next 0 (historyZero a₀ x))
    (heq : ∀ h, h ≠ historyZero a₀ x → π.next 0 h = π'.next 0 h) (hx : ρ 0 a₀ {x} ≠ 0) :
    (envLaw ρ π).map (fun ω ↦ (ω 1).1) ≠ (envLaw ρ π').map (fun ω ↦ (ω 1).1) := by
  intro hlaw
  refine hne (Measure.ext fun s hs ↦ ?_)
  have hint := congrArg (· s) hlaw
  simp only [map_arm_one_envLaw_apply ρ hπ hs, map_arm_one_envLaw_apply ρ (hfirst ▸ hπ) hs] at hint
  -- Split both integrals into the atom `{x}` and its complement, where the kernels agree.
  have hoff : ∫⁻ y in {x}ᶜ, π.next 0 (historyZero a₀ y) s ∂ρ 0 a₀ =
      ∫⁻ y in {x}ᶜ, π'.next 0 (historyZero a₀ y) s ∂ρ 0 a₀ :=
    setLIntegral_congr_fun (measurableSet_singleton x).compl fun y hy ↦ by
      have hyx : historyZero a₀ y ≠ historyZero a₀ x := fun h ↦
        hy (Prod.ext_iff.1 (congrFun h ⟨0, mem_Iic.2 le_rfl⟩)).2
      rw [heq _ hyx]
  have hfin : ∫⁻ y in {x}ᶜ, π.next 0 (historyZero a₀ y) s ∂ρ 0 a₀ ≠ ∞ :=
    ((setLIntegral_mono measurable_const fun _ _ ↦ prob_le_one).trans_lt
      (by simp)).ne
  rw [← lintegral_add_compl _ (measurableSet_singleton x),
    ← lintegral_add_compl (fun y ↦ π'.next 0 (historyZero a₀ y) s) (measurableSet_singleton x),
    hoff, ENNReal.add_left_inj (hoff ▸ hfin), lintegral_singleton, lintegral_singleton] at hint
  exact (ENNReal.mul_left_inj hx (measure_ne_top _ _)).1 hint

end Congr

section Countable

variable {ι : Type*} [MeasurableSpace ι] (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)]

/-- The sets of all arms except the one played in round `0`, in round `0`, and of all arms
afterwards. -/
def complArmZero (t : ℕ) (ω : ℕ → ι × ℝ) : Set ι :=
  if t = 0 then {(ω 0).1}ᶜ else Set.univ

/-- A policy whose first law gives every arm mass `0` plays in the sets `complArmZero`. -/
theorem playsIn_complArmZero (π : Policy ι) [NullSingletonClass π.first] :
    π.PlaysIn complArmZero := by
  refine Policy.playsIn_iff.2 ⟨fun ω ↦ le_antisymm prob_le_one ?_, fun n ω ↦ by
    simp [complArmZero]⟩
  have h := measure_union_le (μ := π.first) {(ω 0).1} {(ω 0).1}ᶜ
  rwa [Set.union_compl_self, measure_univ, measure_singleton, zero_add] at h

/-- The arm of round `0` never lies in its set `complArmZero 0 ω`, so the conclusion of
`ae_forall_mem_of_playsIn` fails for the sets `complArmZero` whatever the policy. -/
theorem not_ae_forall_mem_complArmZero (π : Policy ι) :
    ¬ ∀ᵐ ω ∂envLaw ρ π, ∀ t, (ω t).1 ∈ complArmZero t ω := fun h ↦ by
  obtain ⟨ω, hω⟩ := h.exists
  simpa [complArmZero] using hω 0

/-- The policy on the arms `ℝ` that draws every arm from the uniform law on `[0, 1]`. -/
def uniformIccPolicy : Policy ℝ :=
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  { first := volume.restrict (Set.Icc 0 1)
    next _ := Kernel.const _ (volume.restrict (Set.Icc 0 1))
    isProbabilityMeasure_first := this
    isMarkovKernel_next _ := inferInstance }

/-- The first law of `uniformIccPolicy` is the uniform law on `[0, 1]`. -/
theorem uniformIccPolicy_first : uniformIccPolicy.first = volume.restrict (Set.Icc 0 1) := (rfl)

/-- **Countability is needed in `ae_forall_mem_of_playsIn`.** For the arms `ℝ` and the uniform
first law on `[0, 1]`, the policy plays in the sets `complArmZero`, but the conclusion of
`ae_forall_mem_of_playsIn` fails for them. -/
example (ρ : ℕ → Kernel ℝ ℝ) [∀ t, IsMarkovKernel (ρ t)] :
    uniformIccPolicy.PlaysIn complArmZero ∧
      ¬ ∀ᵐ ω ∂envLaw ρ uniformIccPolicy, ∀ t, (ω t).1 ∈ complArmZero t ω := by
  have : NullSingletonClass uniformIccPolicy.first := by
    rw [uniformIccPolicy_first]
    infer_instance
  exact ⟨playsIn_complArmZero _, not_ae_forall_mem_complArmZero ρ _⟩

end Countable

section Trivial

variable {ι : Type*} [m : MeasurableSpace ι]

/-- With the trivial `σ`-algebra on the arms there is at most one policy. -/
theorem subsingleton_policy_of_eq_bot (hm : m = ⊥) : Subsingleton (Policy ι) := by
  have hμ {μ ν : Measure ι} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν :=
    Measure.ext fun s hs ↦ by
      rcases MeasurableSpace.measurableSet_bot_iff.1 (hm ▸ hs) with rfl | rfl <;> simp
  exact ⟨fun π π' ↦ Policy.ext hμ fun n ↦ Kernel.ext fun _ ↦ hμ⟩

/-- With the trivial `σ`-algebra on the arms, every policy plays in the singleton of any arm,
because a probability measure gives mass `1` to every nonempty set. -/
theorem playsIn_singleton_of_eq_bot (hm : m = ⊥) (π : Policy ι) (a : ι) :
    π.PlaysIn fun _ _ ↦ {a} := by
  have hbot (s : Set ι) (hs : MeasurableSet s) : s = ∅ ∨ s = Set.univ :=
    MeasurableSpace.measurableSet_bot_iff.1 (hm ▸ hs)
  have h {μ : Measure ι} [IsProbabilityMeasure μ] : μ {a} = 1 := by
    rw [← measure_toMeasurable]
    rcases hbot _ (measurableSet_toMeasurable μ {a}) with h | h
    · exact absurd (subset_toMeasurable μ {a} rfl) (by simp [h])
    · rw [h, measure_univ]
  exact Policy.playsIn_iff.2 ⟨fun _ ↦ h, fun _ _ ↦ h⟩

/-- With the trivial `σ`-algebra on the arms, a measurable set of trajectories containing every
trajectory whose first arm is `b` contains every trajectory. -/
theorem eq_univ_of_setOf_arm_zero_subset (hm : m = ⊥) {b : ι} {T : Set (ℕ → ι × ℝ)}
    (hT : MeasurableSet T) (hbT : {ω | (ω 0).1 = b} ⊆ T) : T = Set.univ := by
  -- Every measurable set of trajectories is a preimage under the sequence of rewards.
  let r : (ℕ → ι × ℝ) → ℕ → ℝ := fun ω t ↦ (ω t).2
  have hid : Measurable[MeasurableSpace.comap r inferInstance] (id : (ℕ → ι × ℝ) → _) := by
    refine (@measurable_pi_iff (ℕ → ι × ℝ) ℕ (fun _ ↦ ι × ℝ)
      (MeasurableSpace.comap r inferInstance) _ id).2 fun t ↦ Measurable.prodMk ?_ ?_
    · intro s hs
      rcases MeasurableSpace.measurableSet_bot_iff.1 (hm ▸ hs) with rfl | rfl
      exacts [@MeasurableSet.empty _ (.comap r inferInstance),
        @MeasurableSet.univ _ (.comap r inferInstance)]
    · exact (measurable_pi_apply t).comp (comap_measurable r)
  obtain ⟨N, -, hN⟩ := hid hT
  rw [Set.preimage_id] at hN
  refine Set.eq_univ_of_forall fun ω ↦ ?_
  have hω : (fun t ↦ (b, (ω t).2)) ∈ T := hbT rfl
  rw [← hN] at hω ⊢
  exact hω

/-- With the trivial `σ`-algebra on the arms and two distinct arms `a` and `b`, the first arm of
any policy is not almost surely `a`. -/
theorem not_ae_arm_zero_eq_of_eq_bot (hm : m = ⊥) {a b : ι} (hab : a ≠ b) (π : Policy ι)
    (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] :
    ¬ ∀ᵐ ω ∂envLaw ρ π, (ω 0).1 = a := by
  rw [ae_iff, ← measure_toMeasurable,
    eq_univ_of_setOf_arm_zero_subset hm (measurableSet_toMeasurable _ _)
      (fun ω (hω : (ω 0).1 = b) ↦ subset_toMeasurable _ _ (by simp [hω, hab.symm])),
    measure_univ]
  exact one_ne_zero

/-- **Measurable singletons are needed in `ae_forall_mem_of_playsIn`.** With the trivial
`σ`-algebra on the arms and two distinct arms `a` and `b`, every policy plays in the singletons
`{a}`, but the conclusion of `ae_forall_mem_of_playsIn` fails for them. -/
example (hm : m = ⊥) {a b : ι} (hab : a ≠ b) (π : Policy ι) (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] :
    (π.PlaysIn fun _ _ ↦ {a}) ∧ ¬ ∀ᵐ ω ∂envLaw ρ π, ∀ t, (ω t).1 ∈ ({a} : Set ι) :=
  ⟨playsIn_singleton_of_eq_bot hm π a, fun h ↦
    not_ae_arm_zero_eq_of_eq_bot hm hab π ρ (h.mono fun _ hω ↦ hω 0)⟩

end Trivial

end TauCeti.Examples.BanditPlaysIn
