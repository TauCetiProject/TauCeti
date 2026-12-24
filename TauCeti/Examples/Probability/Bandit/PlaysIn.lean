/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Policy

/-!
# Examples: the hypotheses of `ae_forall_mem_of_playsIn`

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

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace TauCeti.Examples.PlaysIn

open TauCeti.Bandit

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
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = π.first ({(ω 0).1} ∪ {(ω 0).1}ᶜ) := by simp
    _ ≤ π.first {(ω 0).1} + π.first {(ω 0).1}ᶜ := measure_union_le _ _
    _ = π.first {(ω 0).1}ᶜ := by simp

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

instance : NullSingletonClass uniformFirst.first :=
  inferInstanceAs (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))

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
theorem subsingleton_policy (hm : m = ⊥) : Subsingleton (Policy ι) := by
  have h (μ ν : Measure ι) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν :=
    Measure.ext fun s hs ↦ by
      rcases MeasurableSpace.measurableSet_bot_iff.1 (hm ▸ hs) with rfl | rfl <;> simp
  exact ⟨fun π π' ↦ Policy.ext (h _ _) fun n ↦ Kernel.ext fun x ↦ h _ _⟩

/-- For the trivial σ-algebra on the arms, every policy plays in the constant sets `{a}`: the only
measurable superset of `{a}` is everything, so `{a}` has outer measure one for every probability
measure. -/
theorem playsIn_singleton_of_eq_bot (hm : m = ⊥) (π : Policy ι) (a : ι) :
    π.PlaysIn fun _ _ ↦ {a} := by
  have h (μ : Measure ι) [IsProbabilityMeasure μ] : μ {a} = 1 := by
    have hs : MeasurableSet[⊥] (toMeasurable μ {a}) := hm ▸ measurableSet_toMeasurable μ {a}
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with h | h
    · simpa [h] using subset_toMeasurable μ {a}
    · rw [← measure_toMeasurable, h, measure_univ]
  exact Policy.playsIn_iff.2 ⟨fun _ ↦ h _, fun _ _ ↦ h _⟩

/-- For the trivial σ-algebra on the arms, a measurable set of trajectories cannot distinguish two
trajectories with the same rewards. -/
theorem mem_of_measurableSet_of_forall_snd_eq (hm : m = ⊥) {T : Set (ℕ → ι × ℝ)}
    (hT : MeasurableSet T) {ω ω' : ℕ → ι × ℝ} (h : ∀ n, (ω n).2 = (ω' n).2) (hω : ω ∈ T) :
    ω' ∈ T := by
  -- Measurable sets of trajectories are preimages of sets of reward sequences.
  set R : (ℕ → ι × ℝ) → ℕ → ℝ := fun ω n ↦ (ω n).2
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℕ → ι × ℝ)) ≤
      MeasurableSpace.comap R MeasurableSpace.pi := by
    refine iSup_le fun n ↦ measurable_iff_comap_le.1 ?_
    refine Measurable.prodMk (f := fun ω ↦ (ω n).1) (fun s hs ↦ ?_)
      ((measurable_pi_apply n).comp (comap_measurable R))
    rcases MeasurableSpace.measurableSet_bot_iff.1 (hm ▸ hs) with rfl | rfl
    exacts [(MeasurableSpace.comap R _).measurableSet_empty,
      @MeasurableSet.univ _ (MeasurableSpace.comap R _)]
  obtain ⟨T', -, hT'⟩ := MeasurableSpace.measurableSet_comap.1 (hle T hT)
  have hR : R ω = R ω' := funext h
  rw [← hT'] at hω ⊢
  rwa [mem_preimage, ← hR]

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

/-- For the trivial σ-algebra on the arms and two distinct arms `a ≠ b`, the arms of the
interaction of any policy with any environment are not almost surely equal to `a`, although
every policy plays in the sets `{a}`. -/
theorem not_ae_forall_mem_singleton_of_eq_bot (hm : m = ⊥) (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] (π : Policy ι) {a b : ι} (hab : a ≠ b) :
    ¬ ∀ᵐ ω ∂(envLaw ρ π), ∀ t, (ω t).1 ∈ ({a} : Set ι) := by
  intro h
  have hsub : {ω : ℕ → ι × ℝ | (ω 0).1 = b} ⊆ {ω | ¬ ∀ t, (ω t).1 ∈ ({a} : Set ι)} :=
    fun ω hω h' ↦ hab ((h' 0).symm.trans hω)
  have h0 : envLaw ρ π {ω | (ω 0).1 = b} = 0 := measure_mono_null hsub (ae_iff.1 h)
  simp [measure_arm_eq_of_eq_bot hm] at h0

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
