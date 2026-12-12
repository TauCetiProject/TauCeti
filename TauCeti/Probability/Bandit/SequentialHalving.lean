/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.HalvingSchedule
public import TauCeti.Probability.Bandit.Policy

/-!
# Predictable sequential-halving schedules

`IsSequentialHalving L T A π ψ` constrains a policy and a recommendation to follow a halving
schedule: the survivor sets are measurable and known before their phases, and the policy plays
only current survivors with fewer than `T ℓ` plays in phase `ℓ`. Selection by phase sums allows
arbitrary tie-breaking. The recommendation need not be measurable.

`halvingAvailableArms` describes the policy's permitted choices, including at histories that
the policy never reaches. These sets are nonempty at every history satisfying the survivor
conditions. Their membership is measurable and depends only on the earlier rounds.

Under any Markov environment, `IsSequentialHalving.ae_phaseCount_eq` proves that every current
arm receives exactly its phase quota, simultaneously in every phase. This connects selection
by phase sums with selection by empirical means when the quota is positive, and supplies the
play counts used in concentration bounds for elimination schemes.

## References

* Z. Karnin, T. Koren and O. Somekh, *Almost optimal exploration in multi-armed bandits*,
  Proc. ICML 2013, PMLR **28**(3), Algorithm 2.
* T. Lattimore and Cs. Szepesvári, *Bandit algorithms*, Cambridge University Press, 2020,
  Algorithm 22.
* E. Even-Dar, S. Mannor and Y. Mansour, *Action elimination and stopping conditions for the
  multi-armed bandit and reinforcement learning problems*, JMLR **7** (2006), Algorithm 4.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Permitted arms at round `t`: within each phase, a current survivor with fewer than the
phase quota of plays. Outside the `L` phases every arm is permitted. -/
def halvingAvailableArms (L : ℕ) (T : ℕ → ℕ) (A : ℕ → (ℕ → ι × ℝ) → Finset ι)
    (t : ℕ) (ω : ℕ → ι × ℝ) : Set ι :=
  {a | ∀ ℓ < L, phaseStart (Fintype.card ι) T ℓ ≤ t →
    t < phaseStart (Fintype.card ι) T (ℓ + 1) →
    a ∈ A ℓ ω ∧ phaseCount a (phaseStart (Fintype.card ι) T ℓ) t ω < T ℓ}

/-- Membership in the permitted set is precisely the phasewise quota condition. -/
@[simp]
theorem mem_halvingAvailableArms {L t : ℕ} {T : ℕ → ℕ}
    {A : ℕ → (ℕ → ι × ℝ) → Finset ι} {ω : ℕ → ι × ℝ} {a : ι} :
    a ∈ halvingAvailableArms L T A t ω ↔
      ∀ ℓ < L, phaseStart (Fintype.card ι) T ℓ ≤ t →
        t < phaseStart (Fintype.card ι) T (ℓ + 1) →
        a ∈ A ℓ ω ∧ phaseCount a (phaseStart (Fintype.card ι) T ℓ) t ω < T ℓ :=
  Iff.rfl

/-- In a phase, the permitted arms are exactly its survivors still below quota. -/
theorem halvingAvailableArms_eq {L t ℓ : ℕ} {T : ℕ → ℕ}
    {A : ℕ → (ℕ → ι × ℝ) → Finset ι} (hℓ : ℓ < L)
    (hlo : phaseStart (Fintype.card ι) T ℓ ≤ t)
    (hhi : t < phaseStart (Fintype.card ι) T (ℓ + 1)) (ω : ℕ → ι × ℝ) :
    halvingAvailableArms L T A t ω =
      {a | a ∈ A ℓ ω ∧ phaseCount a (phaseStart (Fintype.card ι) T ℓ) t ω < T ℓ} := by
  ext a
  refine ⟨fun h ↦ h ℓ hℓ hlo hhi, fun h j _ hjlo hjhi ↦ ?_⟩
  have hmono := monotone_phaseStart (Fintype.card ι) T
  have : j = ℓ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hj | hj
    · have := hmono (by omega : j + 1 ≤ ℓ)
      omega
    · have := hmono (by omega : ℓ + 1 ≤ j)
      omega
  subst j
  exact h

/-- At and after the end of the schedule there is no restriction on the played arm. -/
theorem halvingAvailableArms_eq_univ {L t : ℕ} {T : ℕ → ℕ}
    (A : ℕ → (ℕ → ι × ℝ) → Finset ι)
    (ht : phaseStart (Fintype.card ι) T L ≤ t) (ω : ℕ → ι × ℝ) :
    halvingAvailableArms L T A t ω = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a ℓ hℓ _ hhi
  have := monotone_phaseStart (Fintype.card ι) T (by omega : ℓ + 1 ≤ L)
  omega

/-- Measurable survivor membership makes permitted-arm membership measurable. -/
theorem measurableSet_mem_halvingAvailableArms [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {L : ℕ} {T : ℕ → ℕ} {A : ℕ → (ℕ → ι × ℝ) → Finset ι}
    (hA : ∀ ℓ < L, ∀ a, MeasurableSet {ω | a ∈ A ℓ ω}) (t : ℕ) (a : ι) :
    MeasurableSet {ω | a ∈ halvingAvailableArms L T A t ω} := by
  simp only [mem_halvingAvailableArms, Set.ofPred_forall]
  refine MeasurableSet.iInter fun ℓ ↦ MeasurableSet.iInter fun hℓ ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (hA ℓ hℓ a).inter
    (measurableSet_lt (measurable_phaseCount a _ _) measurable_const)

/-- The permitted arms are known before the current round if each survivor set is known
before its phase starts. -/
theorem dependsOn_mem_halvingAvailableArms {L : ℕ} {T : ℕ → ℕ}
    {A : ℕ → (ℕ → ι × ℝ) → Finset ι}
    (hA : ∀ ℓ < L, ∀ a, DependsOn (fun ω ↦ a ∈ A ℓ ω)
      (Set.Iio (phaseStart (Fintype.card ι) T ℓ))) (t : ℕ) (a : ι) :
    DependsOn (fun ω ↦ a ∈ halvingAvailableArms L T A t ω) (Set.Iio t) := by
  intro ω ω' h
  apply propext
  simp only [mem_halvingAvailableArms]
  have hmem ℓ (hℓ : ℓ < L) (hlo : phaseStart (Fintype.card ι) T ℓ ≤ t) :
      (a ∈ A ℓ ω) = (a ∈ A ℓ ω') :=
    hA ℓ hℓ a (fun s hs ↦ h s (lt_of_lt_of_le hs hlo))
  have hcount ℓ : phaseCount a (phaseStart (Fintype.card ι) T ℓ) t ω =
      phaseCount a (phaseStart (Fintype.card ι) T ℓ) t ω' :=
    dependsOn_phaseCount a _ _ (fun s hs ↦ h s hs.2)
  refine forall_congr' fun ℓ ↦ forall_congr' fun hℓ ↦
    forall_congr' fun hlo ↦ forall_congr' fun _ ↦ ?_
  rw [hmem ℓ hℓ hlo, hcount ℓ]

/-- A sequential-halving policy, predictable survivor sets, and a final recommendation.
Survivors are ranked by phase sums with arbitrary ties, and only arms below the phase quota
may be sampled. No measurability or predictability of the recommendation is required. -/
structure IsSequentialHalving [MeasurableSpace ι] (L : ℕ) (T : ℕ → ℕ)
    (A : ℕ → (ℕ → ι × ℝ) → Finset ι) (π : Policy ι) (ψ : (ℕ → ι × ℝ) → ι) : Prop where
  /-- The pathwise halving, ranking and recommendation conditions. -/
  survivors : ∀ ω, IsHalvingSurvivors L T (fun ℓ ↦ A ℓ ω) ω (ψ ω)
  /-- Membership in every survivor set used by the schedule is measurable. -/
  measurableSet_mem : ∀ ℓ ≤ L, ∀ a, MeasurableSet {ω | a ∈ A ℓ ω}
  /-- Survivors are determined before their phase begins. -/
  dependsOn_mem : ∀ ℓ ≤ L, ∀ a, DependsOn (fun ω ↦ a ∈ A ℓ ω)
    (Set.Iio (phaseStart (Fintype.card ι) T ℓ))
  /-- The policy samples only current survivors below their quota. -/
  playsIn : π.PlaysIn (halvingAvailableArms L T A)

/-- Every phase has a permitted arm at every history satisfying the survivor conditions,
including histories that the policy never reaches. -/
theorem IsHalvingSurvivors.halvingAvailableArms_nonempty
    {L t : ℕ} {T : ℕ → ℕ} {A : ℕ → (ℕ → ι × ℝ) → Finset ι}
    {ω : ℕ → ι × ℝ} {ψ : ι}
    (h : IsHalvingSurvivors L T (fun ℓ ↦ A ℓ ω) ω ψ) :
    (halvingAvailableArms L T A t ω).Nonempty := by
  by_cases ht : ∃ ℓ < L, phaseStart (Fintype.card ι) T ℓ ≤ t ∧
      t < phaseStart (Fintype.card ι) T (ℓ + 1)
  · obtain ⟨ℓ, hℓ, hlo, hhi⟩ := ht
    rw [halvingAvailableArms_eq hℓ hlo hhi]
    have hcard := h.card_eq_halvingSize hℓ.le
    rw [phaseStart_succ, ← hcard] at hhi
    exact exists_mem_phaseCount_lt hlo hhi ω
  · refine ⟨ψ, fun ℓ hℓ hlo hhi ↦ ?_⟩
    exact (ht ⟨ℓ, hℓ, hlo, hhi⟩).elim

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {L : ℕ} {T : ℕ → ℕ} {A : ℕ → (ℕ → ι × ℝ) → Finset ι}
  {π : Policy ι} {ψ : (ℕ → ι × ℝ) → ι}

/-- Under any Markov environment, a sequential-halving policy plays current survivors below
quota, simultaneously at every round of every phase, almost surely. -/
theorem IsSequentialHalving.ae_mem_and_phaseCount_lt (h : IsSequentialHalving L T A π ψ)
    (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] :
    ∀ᵐ ω ∂envLaw ρ π, ∀ ℓ < L, ∀ t,
      phaseStart (Fintype.card ι) T ℓ ≤ t →
      t < phaseStart (Fintype.card ι) T (ℓ + 1) →
      (ω t).1 ∈ A ℓ ω ∧ phaseCount (ω t).1 (phaseStart (Fintype.card ι) T ℓ) t ω < T ℓ := by
  filter_upwards [ae_forall_mem_of_playsIn ρ h.playsIn] with ω hω
  exact fun ℓ hℓ t hlo hhi ↦ hω t ℓ hℓ hlo hhi

/-- Under any Markov environment, every survivor receives exactly `T ℓ` plays during phase
`ℓ`, simultaneously for all phases and arms, almost surely. Zero quotas are allowed. -/
theorem IsSequentialHalving.ae_phaseCount_eq (h : IsSequentialHalving L T A π ψ)
    (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] :
    ∀ᵐ ω ∂envLaw ρ π, ∀ ℓ < L, ∀ a ∈ A ℓ ω,
      phaseCount a (phaseStart (Fintype.card ι) T ℓ)
        (phaseStart (Fintype.card ι) T (ℓ + 1)) ω = T ℓ := by
  filter_upwards [h.ae_mem_and_phaseCount_lt ρ] with ω hω
  intro ℓ hℓ a ha
  have hcard := (h.survivors ω).card_eq_halvingSize hℓ.le
  rw [phaseStart_succ, ← hcard]
  apply phaseCount_eq_of_forall_mem _ ha
  intro t hlo hhi
  apply hω ℓ hℓ t hlo
  simpa only [phaseStart_succ, ← hcard] using hhi

end TauCeti.Bandit
