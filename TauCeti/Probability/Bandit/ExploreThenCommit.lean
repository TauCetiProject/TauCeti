/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.PrefixSum

/-!
# Explore-then-commit

An explore-then-commit policy with `m` exploration plays first plays every arm `m` times, in any
order, and then commits to an arm whose first `m` rewards have the largest sum. It is specified by
the sets `TauCeti.Bandit.etcArms m t ω` of the arms it may play in round `t` of the trajectory
`ω`, through `TauCeti.Bandit.Policy.PlaysIn`. The specification constrains the policy at every
history, so it allows any exploration order and any tie-breaking rule.

## Main definitions

* `TauCeti.Bandit.etcArms m t ω`: the arms with fewer than `m` plays before round `t`, or, once
  every arm has `m` plays, the arms whose first `m` rewards have the largest sum.
* `TauCeti.Bandit.IsETC m π`: the policy `π` plays in the sets `etcArms m`.

## Main statements

* `TauCeti.Bandit.exists_isETC`: with finitely many arms, an explore-then-commit policy exists for
  every number of exploration plays.
* `TauCeti.Bandit.IsETC.ae_pullCount_mul_card_eq`: almost surely every arm has exactly `m` plays
  in the first `m * K` rounds, `K` being the number of arms.
* `TauCeti.Bandit.IsETC.integral_pullCount_le`: comparing an arm `a` with an arm `b` of larger
  mean, the expected pull count of `a` after `n ≥ m * K` rounds is at most
  `m + (n - m * K) * exp (-m (μ_b - μ_a)² / (4 c))` when both reward laws are `c`-sub-Gaussian.
* `TauCeti.Bandit.etc_regret_le`: the regret of explore-then-commit on a `c`-sub-Gaussian bandit,
  `m ∑ Δ_a + (n - m K) ∑ Δ_a exp (-m Δ_a² / (4 c))`.

The concentration step is `TauCeti.Bandit.hasSubgaussianMGF_prefixNoise_sub`: the centered sums of
the first `m` rewards of two arms differ by a sub-Gaussian variable with variance proxy `2 c m`
under any policy, so no independence of the rewards of an arm is needed.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Algorithm 1 and Theorem 6.1, for
  `1`-sub-Gaussian rewards and exploration in cyclic order. The Lean Machine Learning library
  also formalizes a bound of this form, in its own model of the interaction.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι]

section Arms

/-- The arms that explore-then-commit with `m` exploration plays may play in round `t` of the
trajectory `ω`: an arm with fewer than `m` plays before round `t`, or, once every arm has at least
`m` plays, an arm whose first `m` rewards have the largest sum. -/
def etcArms (m t : ℕ) (ω : ℕ → ι × ℝ) : Set ι :=
  {a | pullCount a t ω < m ∨
    ((∀ b, m ≤ pullCount b t ω) ∧ ∀ b, prefixSum b m t ω ≤ prefixSum a m t ω)}

variable {m t : ℕ} {ω : ℕ → ι × ℝ} {a : ι}

/-- Membership in `TauCeti.Bandit.etcArms`. -/
@[simp]
theorem mem_etcArms_iff : a ∈ etcArms m t ω ↔ pullCount a t ω < m ∨
    ((∀ b, m ≤ pullCount b t ω) ∧ ∀ b, prefixSum b m t ω ≤ prefixSum a m t ω) :=
  Iff.rfl

/-- With no exploration plays every arm may be played. -/
@[simp]
theorem etcArms_zero : etcArms 0 t ω = Set.univ := by
  ext a
  simp

/-- With finitely many arms, some arm may be played in every round. -/
theorem etcArms_nonempty [Finite ι] [Nonempty ι] (m t : ℕ) (ω : ℕ → ι × ℝ) :
    (etcArms m t ω).Nonempty := by
  have := Fintype.ofFinite ι
  by_cases h : ∃ a, pullCount a t ω < m
  · obtain ⟨a, ha⟩ := h
    exact ⟨a, .inl ha⟩
  · push Not at h
    obtain ⟨a, -, ha⟩ := exists_max_image univ (fun b ↦ prefixSum b m t ω) univ_nonempty
    exact ⟨a, .inr ⟨h, fun b ↦ ha b (mem_univ b)⟩⟩

/-- The arms that may be played in round `t` depend only on the rounds before `t`. -/
theorem dependsOn_etcArms (m t : ℕ) : DependsOn (etcArms (ι := ι) m t) (Set.Iio t) := by
  intro ω ω' h
  have hcount (b : ι) : pullCount b t ω = pullCount b t ω' := dependsOn_pullCount b t h
  have hsum (b : ι) : prefixSum b m t ω = prefixSum b m t ω' := dependsOn_prefixSum b m t h
  ext a
  simp only [mem_etcArms_iff, hcount, hsum]

/-- With countably many arms, the event that an arm may be played in round `t` is measurable. -/
theorem measurableSet_mem_etcArms [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (m t : ℕ) (a : ι) : MeasurableSet {ω | a ∈ etcArms m t ω} := by
  simp only [mem_etcArms_iff, Set.ofPred_or, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt (measurable_pullCount a t) measurable_const).union
    ((MeasurableSet.iInter fun b ↦
        measurableSet_le measurable_const (measurable_pullCount b t)).inter
      (MeasurableSet.iInter fun b ↦
        measurableSet_le (measurable_prefixSum b m t) (measurable_prefixSum a m t)))

end Arms

/-! ### Trajectories of explore-then-commit -/

section Trajectory

variable [Fintype ι] {m n : ℕ} {ω : ℕ → ι × ℝ}

-- While some arm has fewer than `m` plays, the arm played is one of them, so the exploration
-- rounds are the first `m * K` rounds and fill every arm exactly to `m` plays.
private lemma pullCount_mul_card_eq_of_forall_mem (hω : ∀ t, (ω t).1 ∈ etcArms m t ω) (a : ι) :
    pullCount a (m * Fintype.card ι) ω = m := by
  have h : phaseCount a 0 (0 + #(univ : Finset ι) * m) ω = m := by
    refine phaseCount_eq_of_forall_mem (fun t _ ht ↦ ⟨mem_univ _, ?_⟩) (mem_univ a)
    rcases hω t with h | ⟨h, -⟩
    · rwa [pullCount_eq_phaseCount] at h
    · obtain ⟨b, -, hb⟩ := exists_mem_phaseCount_lt (A := univ) (Nat.zero_le t) ht ω
      rw [← pullCount_eq_phaseCount] at hb
      exact absurd (h b) (not_le.2 hb)
  rwa [zero_add, card_univ, mul_comm, ← pullCount_eq_phaseCount] at h

private lemma le_pullCount_of_forall_mem (hω : ∀ t, (ω t).1 ∈ etcArms m t ω) {t : ℕ}
    (ht : m * Fintype.card ι ≤ t) (a : ι) : m ≤ pullCount a t ω :=
  pullCount_mul_card_eq_of_forall_mem hω a ▸ monotone_pullCount a ω ht

-- After the exploration rounds the arm `a` is played only if its first `m` rewards sum to at
-- least those of `b`. The prefix sums no longer change then, so they can be read at round `n`.
private lemma pullCount_le_of_forall_mem (hω : ∀ t, (ω t).1 ∈ etcArms m t ω)
    (hmn : m * Fintype.card ι ≤ n) (a b : ι) :
    pullCount a n ω ≤
      m + if prefixSum b m n ω ≤ prefixSum a m n ω then n - m * Fintype.card ι else 0 := by
  have hsplit := phaseCount_add_phaseCount (a := a) (ω := ω) (Nat.zero_le _) hmn
  rw [← pullCount_eq_phaseCount, ← pullCount_eq_phaseCount,
    pullCount_mul_card_eq_of_forall_mem hω a] at hsplit
  rw [← hsplit]
  refine Nat.add_le_add_left ?_ _
  split_ifs with hab
  · exact phaseCount_le_sub a _ n ω
  · rw [phaseCount_def]
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht hta ↦ hab ?_)).le
    obtain ⟨hlo, hhi⟩ := mem_Ico.1 ht
    rcases hta ▸ hω t with h | ⟨-, h⟩
    · exact absurd (le_pullCount_of_forall_mem hω hlo a) (not_le.2 h)
    · rw [← prefixSum_eq_of_le_pullCount hhi.le (le_pullCount_of_forall_mem hω hlo b),
        ← prefixSum_eq_of_le_pullCount hhi.le (le_pullCount_of_forall_mem hω hlo a)]
      exact h b

end Trajectory

/-! ### Explore-then-commit policies -/

variable [MeasurableSpace ι]

/-- The policy `π` is an explore-then-commit policy with `m` exploration plays: while some arm
has fewer than `m` plays it plays such an arm, and afterwards it plays an arm whose first `m`
rewards have the largest sum, ties broken in any way. -/
def IsETC (m : ℕ) (π : Policy ι) : Prop :=
  π.PlaysIn (etcArms m)

/-- Unfolding `TauCeti.Bandit.IsETC`. -/
theorem isETC_iff {m : ℕ} {π : Policy ι} : IsETC m π ↔ π.PlaysIn (etcArms m) :=
  Iff.rfl

/-- Every policy is an explore-then-commit policy with no exploration plays. -/
theorem isETC_zero (π : Policy ι) : IsETC 0 π :=
  Policy.playsIn_iff.2 ⟨fun ω ↦ by simp, fun n ω ↦ by simp⟩

/-- With finitely many arms, an explore-then-commit policy exists for every number of exploration
plays. -/
theorem exists_isETC [Finite ι] [Nonempty ι] [MeasurableSingletonClass ι] (m : ℕ) :
    ∃ π : Policy ι, IsETC m π :=
  Policy.exists_playsIn (etcArms_nonempty m) (dependsOn_etcArms m) (measurableSet_mem_etcArms m)

variable [Fintype ι] [MeasurableSingletonClass ι] {m n : ℕ} {π : Policy ι}

/-- Under an explore-then-commit policy with `m` exploration plays, in any environment, almost
surely every arm has exactly `m` plays in the first `m * K` rounds. -/
theorem IsETC.ae_pullCount_mul_card_eq (hπ : IsETC m π) (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] :
    ∀ᵐ ω ∂envLaw ρ π, ∀ a, pullCount a (m * Fintype.card ι) ω = m := by
  filter_upwards [ae_forall_mem_of_playsIn ρ hπ] with ω hω
  exact pullCount_mul_card_eq_of_forall_mem hω

/-- Under an explore-then-commit policy with `m` exploration plays and a horizon `n ≥ m * K`, the
expected pull count of an arm `a` is at most `m + (n - m * K) * exp (-m (μ_b - μ_a)² / (4 c))` for
every arm `b` of mean at least that of `a`, if the reward laws of `a` and `b` are `c`-sub-Gaussian
about their means. -/
theorem IsETC.integral_pullCount_le (hπ : IsETC m π) (hmn : m * Fintype.card ι ≤ n)
    (ν : ι → ProbabilityMeasure ℝ) {c : ℝ≥0} {a b : ι}
    (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hb : HasSubgaussianMGF (fun x ↦ x - mean ν b) c (ν b : Measure ℝ))
    (hab : mean ν a ≤ mean ν b) :
    ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤
      m + ((n : ℝ) - m * Fintype.card ι) *
        Real.exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c)) := by
  -- On the event `F` the arm `a` may be played after exploration.
  set F := {ω | m ≤ pullCount a n ω ∧ m ≤ pullCount b n ω ∧ prefixSum b m n ω ≤ prefixSum a m n ω}
  have hF : MeasurableSet F :=
    (measurableSet_le measurable_const (measurable_pullCount a n)).inter
      ((measurableSet_le measurable_const (measurable_pullCount b n)).inter
        (measurableSet_le (measurable_prefixSum b m n) (measurable_prefixSum a m n)))
  have hbound : ∀ᵐ ω ∂banditLaw ν π,
      (pullCount a n ω : ℝ) ≤ m + ((n : ℝ) - m * Fintype.card ι) * F.indicator 1 ω := by
    have hae := ae_forall_mem_of_playsIn (fun _ ↦ rewardKernel ν) hπ
    rw [← banditLaw_def] at hae
    filter_upwards [hae] with ω hω
    have h := pullCount_le_of_forall_mem hω hmn a b
    by_cases hωF : ω ∈ F
    · simp only [hωF.2.2, ↓reduceIte] at h
      rw [Set.indicator_of_mem hωF, Pi.one_apply, mul_one]
      exact_mod_cast (Nat.cast_le.2 h).trans_eq (by push_cast [Nat.cast_sub hmn]; ring)
    · rw [Set.indicator_of_notMem hωF, mul_zero, add_zero]
      refine (Nat.cast_le.2 h).trans ?_
      have hab : ¬prefixSum b m n ω ≤ prefixSum a m n ω := fun h' ↦
        hωF ⟨le_pullCount_of_forall_mem hω hmn a, le_pullCount_of_forall_mem hω hmn b, h'⟩
      simp only [hab, ↓reduceIte, add_zero, le_refl]
  have hint : Integrable (fun ω ↦ (pullCount a n ω : ℝ)) (banditLaw ν π) :=
    .of_bound (by fun_prop) n (.of_forall fun ω ↦ by
      simpa [pullCount_eq_phaseCount] using phaseCount_le_sub a 0 n ω)
  calc ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π
      ≤ ∫ ω, (m + ((n : ℝ) - m * Fintype.card ι) * F.indicator 1 ω) ∂banditLaw ν π :=
        integral_mono_ae hint ((integrable_const _).add
          (((integrable_indicator_iff hF).2 (integrable_const 1).integrableOn).const_mul _)) hbound
    _ = m + ((n : ℝ) - m * Fintype.card ι) * (banditLaw ν π).real F := by
        rw [integral_add (integrable_const _)
          (((integrable_indicator_iff hF).2 (integrable_const 1).integrableOn).const_mul _),
          integral_const_mul, integral_indicator_one hF]
        simp
    _ ≤ _ := by
        gcongr
        · exact sub_nonneg.2 (by exact_mod_cast hmn)
        · exact measureReal_prefixSum_le_prefixSum_le ν π a ha b hb hab m n

/-- **Regret of explore-then-commit.** On a bandit whose reward laws are `c`-sub-Gaussian about
their means, an explore-then-commit policy with `m` exploration plays has, at every horizon
`n ≥ m * K`, regret at most `m ∑ Δ_a + (n - m K) ∑ Δ_a exp (-m Δ_a² / (4 c))`. -/
theorem etc_regret_le [Nonempty ι] (ν : ι → ProbabilityMeasure ℝ) {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (π : Policy ι)
    (hπ : IsETC m π) (hmn : m * Fintype.card ι ≤ n) :
    regret ν π n ≤ m * ∑ a, gap ν a +
      ((n : ℝ) - m * Fintype.card ι) * ∑ a, gap ν a * Real.exp (-(m * gap ν a ^ 2) / (4 * c)) := by
  obtain ⟨b, hb⟩ := exists_gap_eq_zero ν
  have hgap (a : ι) : gap ν a = mean ν b - mean ν a := by
    rw [gap_def] at hb ⊢
    linarith
  have hmean (a : ι) : Integrable (fun x ↦ x) (ν a : Measure ℝ) := by
    refine (Integrable.add (hν a).integrable (integrable_const (mean ν a))).congr
      (.of_forall fun x ↦ ?_)
    simp
  rw [regret_eq_sum_gap_mul_integral_pullCount π hmean n, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  have h := hπ.integral_pullCount_le hmn ν (hν a) (hν b)
    (by linarith [hgap a, gap_nonneg ν a])
  rw [← hgap a] at h
  calc gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π
      ≤ gap ν a * (m + ((n : ℝ) - m * Fintype.card ι) *
          Real.exp (-(m * gap ν a ^ 2) / (4 * c))) :=
        mul_le_mul_of_nonneg_left h (gap_nonneg ν a)
    _ = _ := by ring

end TauCeti.Bandit
