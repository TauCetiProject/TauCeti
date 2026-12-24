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
order, and then commits to an arm whose first `m` rewards have the largest sum, ties broken in
any way. We specify such policies by the sets of arms they may play,
`TauCeti.Bandit.etcArms m t ω`, through `TauCeti.Bandit.Policy.PlaysIn`, so that the rule
constrains every history and the analysis covers every exploration order and tie-breaking rule.

## Main definitions

* `TauCeti.Bandit.etcArms m t ω`: the arms with fewer than `m` plays before round `t` and, once
  every arm has `m` plays, the arms whose first `m` rewards have the largest sum.
* `TauCeti.Bandit.IsETC m π`: the policy `π` plays in the sets `etcArms m`.

## Main statements

* `TauCeti.Bandit.exists_isETC`: with finitely many arms, explore-then-commit policies exist for
  every number of exploration plays.
* `TauCeti.Bandit.pullCount_eq_of_forall_mem_etcArms`: on a trajectory that follows the rule,
  every arm has exactly `m` plays in the first `m * Fintype.card ι` rounds.
* `TauCeti.Bandit.IsETC.measureReal_arm_le`: after exploration, the probability that a round
  plays the arm `a` is at most `exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c))` for every arm
  `b` of larger mean, when the centred reward laws of `a` and `b` are `c`-sub-Gaussian.
* `TauCeti.Bandit.IsETC.regret_le`: for a `c`-sub-Gaussian bandit and `m * K ≤ n`, the regret
  after `n` rounds is at most
  `m * ∑ a, Δ_a + (n - m * K) * ∑ a, Δ_a * exp (-(m * Δ_a ^ 2) / (4 * c))`,
  where `K = Fintype.card ι` and `Δ_a = gap ν a`.

For `c = 0` the division by zero makes the exponential `1`, and the bound reads
`(n - m * (K - 1)) * ∑ a, Δ_a`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Algorithm 1 and Theorem 6.1, there
  for `c = 1`, cyclic exploration and `1 ≤ m ≤ n / K`. The Lean Machine Learning library
  formalizes the bound with a variance proxy in its own model of the interaction; the proof here
  follows the book in the law `TauCeti.Bandit.banditLaw`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι]

section Arms

/-- The arms that an explore-then-commit policy with `m` exploration plays may play in round `t`
of the trajectory `ω`: an arm with fewer than `m` plays before round `t` or, once every arm has
`m` plays, an arm whose first `m` rewards have the largest sum. -/
def etcArms (m t : ℕ) (ω : ℕ → ι × ℝ) : Set ι :=
  {a | pullCount a t ω < m ∨
    ((∀ b, m ≤ pullCount b t ω) ∧ ∀ b, prefixSum b m t ω ≤ prefixSum a m t ω)}

variable {m t : ℕ} {ω : ℕ → ι × ℝ} {a : ι}

/-- Membership in `TauCeti.Bandit.etcArms`. -/
@[simp]
theorem mem_etcArms : a ∈ etcArms m t ω ↔ pullCount a t ω < m ∨
    ((∀ b, m ≤ pullCount b t ω) ∧ ∀ b, prefixSum b m t ω ≤ prefixSum a m t ω) :=
  Iff.rfl

/-- Without exploration every arm is allowed. -/
@[simp]
theorem etcArms_zero_left : etcArms 0 t ω = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ Or.inr ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ by simp⟩

/-- With finitely many arms some arm is allowed at every history. -/
theorem etcArms_nonempty [Finite ι] [Nonempty ι] (m t : ℕ) (ω : ℕ → ι × ℝ) :
    (etcArms m t ω).Nonempty := by
  cases nonempty_fintype ι
  by_cases h : ∀ b, m ≤ pullCount b t ω
  · obtain ⟨a, -, ha⟩ := exists_max_image univ (fun b ↦ prefixSum b m t ω) univ_nonempty
    exact ⟨a, Or.inr ⟨h, fun b ↦ ha b (mem_univ b)⟩⟩
  · simp only [not_forall, not_le] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Or.inl ha⟩

/-- With countably many arms, membership in the allowed set is a measurable event. -/
theorem measurableSet_mem_etcArms [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (m t : ℕ) (a : ι) : MeasurableSet {ω | a ∈ etcArms m t ω} := by
  simp only [mem_etcArms, Set.ofPred_or, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt (measurable_pullCount a t) measurable_const).union
    ((MeasurableSet.iInter fun b ↦
        measurableSet_le measurable_const (measurable_pullCount b t)).inter
      (MeasurableSet.iInter fun b ↦
        measurableSet_le (measurable_prefixSum b m t) (measurable_prefixSum a m t)))

/-- The allowed arms in round `t` depend only on the rounds before `t`. -/
theorem dependsOn_mem_etcArms (m t : ℕ) (a : ι) :
    DependsOn (fun ω ↦ a ∈ etcArms m t ω) (Set.Iio t) := by
  intro ω ω' h
  have hN (b : ι) : pullCount b t ω = pullCount b t ω' := dependsOn_pullCount b t h
  have hS (b : ι) : prefixSum b m t ω = prefixSum b m t ω' := dependsOn_prefixSum b m t h
  simp only [mem_etcArms, hN, hS]

end Arms

section Pathwise

variable [Fintype ι] {m : ℕ} {ω : ℕ → ι × ℝ}

/-- **Exploration.** On a trajectory whose arms are allowed in every round, every arm is played
exactly `m` times in the first `m * Fintype.card ι` rounds: while some arm has fewer than `m`
plays, only such arms are allowed. -/
theorem pullCount_eq_of_forall_mem_etcArms (hω : ∀ t, (ω t).1 ∈ etcArms m t ω) (a : ι) :
    pullCount a (m * Fintype.card ι) ω = m := by
  have h := phaseCount_eq_of_forall_mem (A := univ) (u := 0) (T := m) (ω := ω) (a := a)
    (fun t _ ht ↦ ⟨mem_univ _, ?_⟩) (mem_univ a)
  · rwa [zero_add, card_univ, mul_comm, ← pullCount_eq_phaseCount] at h
  · obtain ⟨b, -, hb⟩ := exists_mem_phaseCount_lt (A := univ) (Nat.zero_le t) ht ω
    rw [← pullCount_eq_phaseCount] at hb ⊢
    exact (hω t).resolve_right fun h' ↦ (h'.1 b).not_gt hb

/-- On a trajectory whose arms are allowed in every round, every arm has at least `m` plays
before every round `t ≥ m * Fintype.card ι`. -/
theorem le_pullCount_of_forall_mem_etcArms (hω : ∀ t, (ω t).1 ∈ etcArms m t ω) {t : ℕ}
    (ht : m * Fintype.card ι ≤ t) (b : ι) : m ≤ pullCount b t ω :=
  (pullCount_eq_of_forall_mem_etcArms hω b).symm.le.trans (pullCount_mono b ω ht)

/-- **Commitment.** On a trajectory whose arms are allowed in every round, the arm of a round
`t ≥ m * Fintype.card ι` has the largest sum of its first `m` rewards. -/
theorem prefixSum_le_of_forall_mem_etcArms (hω : ∀ t, (ω t).1 ∈ etcArms m t ω) {t : ℕ}
    (ht : m * Fintype.card ι ≤ t) (b : ι) : prefixSum b m t ω ≤ prefixSum (ω t).1 m t ω :=
  ((hω t).resolve_left (le_pullCount_of_forall_mem_etcArms hω ht _).not_gt).2 b

end Pathwise

section Policy

variable [MeasurableSpace ι]

/-- The policy `π` is an explore-then-commit policy with `m` exploration plays: at every history
it plays an arm with fewer than `m` plays while there is one, and afterwards an arm whose first
`m` rewards have the largest sum, ties broken in any way. -/
def IsETC (m : ℕ) (π : Policy ι) : Prop :=
  π.PlaysIn (etcArms m)

/-- Unfolding `TauCeti.Bandit.IsETC`. -/
theorem isETC_iff {m : ℕ} {π : Policy ι} : IsETC m π ↔ π.PlaysIn (etcArms m) :=
  Iff.rfl

/-- Every policy is an explore-then-commit policy without exploration. -/
theorem isETC_zero (π : Policy ι) : IsETC 0 π := by
  simp only [isETC_iff, Policy.playsIn_iff, etcArms_zero_left, measure_univ, implies_true,
    and_self]

/-- With finitely many arms there is an explore-then-commit policy for every number `m` of
exploration plays; it can be taken deterministic. -/
theorem exists_isETC [MeasurableSingletonClass ι] [Finite ι] [Nonempty ι] (m : ℕ) :
    ∃ π : Policy ι, IsETC m π :=
  Policy.exists_playsIn (etcArms_nonempty m) (measurableSet_mem_etcArms m)
    (dependsOn_mem_etcArms m)

variable [MeasurableSingletonClass ι] [Fintype ι] {m : ℕ} {π : Policy ι}

/-- Under any environment, an explore-then-commit policy almost surely plays every arm exactly
`m` times in the first `m * Fintype.card ι` rounds. -/
theorem IsETC.ae_pullCount_eq (h : IsETC m π) (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] :
    ∀ᵐ ω ∂envLaw ρ π, ∀ a, pullCount a (m * Fintype.card ι) ω = m := by
  filter_upwards [ae_forall_mem_of_playsIn ρ h] with ω hω
  exact pullCount_eq_of_forall_mem_etcArms hω

/-- The exponent of the tail bound: `(m * Δ) ^ 2 / (2 * (c * (2 * m))) = m * Δ ^ 2 / (4 * c)`,
also when `m` or `c` is zero. -/
private lemma sq_div_eq (m : ℕ) (c Δ : ℝ) :
    (m * Δ) ^ 2 / (2 * (c * (2 * m))) = m * Δ ^ 2 / (4 * c) := by
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  rcases eq_or_ne c 0 with hc | hc
  · simp [hc]
  field_simp
  ring

variable {ν : ι → ProbabilityMeasure ℝ} {c : ℝ≥0}

/-- **The commitment error.** For an explore-then-commit policy, after the exploration rounds the
probability that round `t` plays the arm `a` is at most
`exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c))` for every arm `b` of at least the same mean,
if the centred reward laws of `a` and `b` are `c`-sub-Gaussian. On that event the first `m`
rewards of `a` sum to at least those of `b`. -/
theorem IsETC.measureReal_arm_le (h : IsETC m π) {a b : ι}
    (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hb : HasSubgaussianMGF (fun x ↦ x - mean ν b) c (ν b : Measure ℝ))
    (hab : mean ν a ≤ mean ν b) {t : ℕ} (ht : m * Fintype.card ι ≤ t) :
    (banditLaw ν π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) ≤
      Real.exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c)) := by
  have hε : 0 ≤ (m : ℝ) * (mean ν b - mean ν a) := by
    have := sub_nonneg.2 hab
    positivity
  have hD := (hasSubgaussianMGF_prefixNoise_sub ν π a ha b hb m t).measure_ge_le hε
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, neg_div,
    sq_div_eq, ← neg_div] at hD
  refine le_trans ?_ hD
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  rw [banditLaw_def]
  filter_upwards [ae_forall_mem_of_playsIn _ h] with ω hω hωa
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hωa
  have hS := prefixSum_le_of_forall_mem_etcArms hω ht b
  rw [hωa] at hS
  simp only [prefixNoise_eq_sub,
    min_eq_left (le_pullCount_of_forall_mem_etcArms hω ht _)]
  linarith

/-- **The expected pull count of an arm.** For an explore-then-commit policy and `m * K ≤ n`, the
expected number of plays of the arm `a` in the first `n` rounds is at most
`m + (n - m * K) * exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c))` for every arm `b` of at least
the same mean, if the centred reward laws of `a` and `b` are `c`-sub-Gaussian. -/
theorem IsETC.integral_pullCount_le (h : IsETC m π) {a b : ι}
    (ha : HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hb : HasSubgaussianMGF (fun x ↦ x - mean ν b) c (ν b : Measure ℝ))
    (hab : mean ν a ≤ mean ν b) {n : ℕ} (hn : m * Fintype.card ι ≤ n) :
    ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤
      m + (n - m * Fintype.card ι) * Real.exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c)) := by
  have hexpl : ∫ ω, (pullCount a (m * Fintype.card ι) ω : ℝ) ∂banditLaw ν π = m := by
    rw [banditLaw_def, integral_congr_ae (g := fun _ ↦ (m : ℝ))]
    · simp
    · filter_upwards [h.ae_pullCount_eq _] with ω hω
      rw [hω a]
  rw [Measure.integral_pullCount, ← sum_range_add_sum_Ico _ hn, ← Measure.integral_pullCount,
    hexpl]
  gcongr
  calc ∑ t ∈ Ico (m * Fintype.card ι) n, (banditLaw ν π).real ((fun ω ↦ (ω t).1) ⁻¹' {a})
      ≤ ∑ _t ∈ Ico (m * Fintype.card ι) n,
          Real.exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c)) :=
        sum_le_sum fun t ht ↦ h.measureReal_arm_le ha hb hab (mem_Ico.1 ht).1
    _ = (n - m * Fintype.card ι) * Real.exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c)) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_mul]

/-- **Regret of explore-then-commit.** For a bandit whose centred reward laws are all
`c`-sub-Gaussian, an explore-then-commit policy with `m` exploration plays and `m * K ≤ n`, where
`K = Fintype.card ι`, the regret after `n` rounds is at most
`m * ∑ a, gap ν a + (n - m * K) * ∑ a, gap ν a * exp (-(m * gap ν a ^ 2) / (4 * c))`. -/
theorem IsETC.regret_le [Nonempty ι] (h : IsETC m π)
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) {n : ℕ}
    (hn : m * Fintype.card ι ≤ n) :
    regret ν π n ≤ m * ∑ a, gap ν a +
      (n - m * Fintype.card ι) * ∑ a, gap ν a * Real.exp (-(m * gap ν a ^ 2) / (4 * c)) := by
  have hint (a : ι) : Integrable (fun x ↦ x) (ν a : Measure ℝ) := by
    exact ((hν a).integrable.add (integrable_const (mean ν a))).congr
      (.of_forall fun x ↦ by simp)
  obtain ⟨b, hb⟩ := exists_gap_eq_zero ν
  have hgap (a : ι) : gap ν a = mean ν b - mean ν a := by
    have := gap_def ν b
    rw [gap_def]
    linarith
  rw [regret_eq_sum_gap_mul_integral_pullCount π hint, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  have hab : mean ν a ≤ mean ν b := (gap_eq_zero_iff ν b).1 hb a
  calc gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π
      ≤ gap ν a * (m + (n - m * Fintype.card ι) *
          Real.exp (-(m * (mean ν b - mean ν a) ^ 2) / (4 * c))) :=
        mul_le_mul_of_nonneg_left (h.integral_pullCount_le (hν a) (hν b) hab hn) (gap_nonneg ν a)
    _ = m * gap ν a + (n - m * Fintype.card ι) *
          (gap ν a * Real.exp (-(m * gap ν a ^ 2) / (4 * c))) := by
        rw [← hgap]
        ring

end Policy

end TauCeti.Bandit
