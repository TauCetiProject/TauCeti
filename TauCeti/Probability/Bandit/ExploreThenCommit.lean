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
order, and then, in every later round, plays an arm whose first `m` rewards have the largest sum,
with ties broken arbitrarily, possibly differently from round to round. It is specified here by
the sets of arms it may play, `TauCeti.Bandit.etcArms m t ω`, through
`TauCeti.Bandit.Policy.PlaysIn`: the predicate `TauCeti.Bandit.IsETC m π` constrains the arm of
every round but leaves the exploration order and the tie-breaking free.

The analysis compares the first `m` rewards of each arm, `TauCeti.Bandit.prefixSum b m t ω`,
rather than empirical means: once every arm has `m` plays, these sums are frozen, so the arm
played in any later round beats a fixed optimal arm in the comparison of their first `m`
rewards. For a fixed candidate arm and a fixed optimal arm whose centered reward laws are
sub-Gaussian, the difference of their centered prefixes is sub-Gaussian under every policy by
`TauCeti.Bandit.hasSubgaussianMGF_prefixNoise_sub`, which bounds the probability of that event.

## Main definitions

* `TauCeti.Bandit.etcArms m t ω`: the arms with fewer than `m` plays before round `t`, and, once
  every arm has `m` plays, the arms whose first `m` rewards have the largest sum.
* `TauCeti.Bandit.IsETC m π`: the policy `π` plays in the sets `etcArms m`.

## Main statements

* `TauCeti.Bandit.exists_isETC`: for countably many arms, deterministic explore-then-commit
  policies exist for every `m`.
* `TauCeti.Bandit.IsETC.integral_pullCount_le`: on a `c`-sub-Gaussian bandit, after `n ≥ m K`
  rounds an arm `a` has at most `m + (n - m K) exp (-m Δ_a² / (4 c))` expected plays.
* `TauCeti.Bandit.etc_regret_le`: the regret of explore-then-commit on a `c`-sub-Gaussian bandit
  after `n ≥ m K` rounds is at most `m ∑ Δ_a + (n - m K) ∑ Δ_a exp (-m Δ_a² / (4 c))`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Algorithm 1 and Theorem 6.1, for
  variance proxy `1` and exploration in cyclic order.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι]

section Arms

/-- The arms that an explore-then-commit policy with `m` exploration plays may play in round `t`
of the trajectory `ω`: the arms with fewer than `m` plays before round `t`, and, once every arm
has `m` plays, the arms whose first `m` rewards have the largest sum. -/
def etcArms (m t : ℕ) (ω : ℕ → ι × ℝ) : Set ι :=
  {a | pullCount a t ω < m ∨
    ((∀ b, m ≤ pullCount b t ω) ∧ ∀ b, prefixSum b m t ω ≤ prefixSum a m t ω)}

variable {m t n : ℕ} {ω : ℕ → ι × ℝ} {a : ι}

/-- Membership in `TauCeti.Bandit.etcArms`. -/
@[simp]
theorem mem_etcArms : a ∈ etcArms m t ω ↔ pullCount a t ω < m ∨
    ((∀ b, m ≤ pullCount b t ω) ∧ ∀ b, prefixSum b m t ω ≤ prefixSum a m t ω) :=
  Iff.rfl

/-- With no exploration plays, every arm is allowed. -/
@[simp]
theorem etcArms_zero_left (t : ℕ) (ω : ℕ → ι × ℝ) : etcArms 0 t ω = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ mem_etcArms.2 <| .inr ⟨fun _ ↦ Nat.zero_le _, by simp⟩

/-- In the first round every arm is allowed. -/
@[simp]
theorem etcArms_zero_right (m : ℕ) (ω : ℕ → ι × ℝ) : etcArms m 0 ω = Set.univ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact etcArms_zero_left 0 ω
  · exact Set.eq_univ_of_forall fun a ↦ mem_etcArms.2 <| .inl (by rwa [pullCount_zero])

/-- Some arm is allowed in every round. -/
theorem etcArms_nonempty [Nonempty ι] (m t : ℕ) (ω : ℕ → ι × ℝ) :
    (etcArms m t ω).Nonempty := by
  by_cases h : ∃ a, pullCount a t ω < m
  · obtain ⟨a, ha⟩ := h
    exact ⟨a, .inl ha⟩
  push Not at h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  -- Every arm was played before round `t`, so there are finitely many arms.
  have : Finite ι := Finite.of_surjective (fun s : Fin t ↦ (ω s).1) fun a ↦ by
    have hpos := hm.trans_le (h a)
    rw [pullCount_eq_phaseCount, phaseCount_def] at hpos
    obtain ⟨s, hs⟩ := card_pos.1 hpos
    rw [mem_filter, mem_Ico] at hs
    exact ⟨⟨s, hs.1.2⟩, hs.2⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun b ↦ prefixSum b m t ω
  exact ⟨a, .inr ⟨h, ha⟩⟩

/-- The arms allowed in round `t` are determined by the rounds before `t`. -/
theorem dependsOn_etcArms (m t : ℕ) : DependsOn (etcArms (ι := ι) m t) (Set.Iio t) := by
  intro ω ω' h
  ext a
  simp only [mem_etcArms, dependsOn_pullCount _ t h, dependsOn_prefixSum _ m t h]

/-- Each arm is allowed on a measurable set of trajectories. -/
theorem measurableSet_mem_etcArms [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (m t : ℕ) (a : ι) : MeasurableSet {ω | a ∈ etcArms m t ω} := by
  simp only [mem_etcArms, Set.ofPred_or, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt (measurable_pullCount a t) measurable_const).union
    ((MeasurableSet.iInter fun b ↦
        measurableSet_le measurable_const (measurable_pullCount b t)).inter
      (MeasurableSet.iInter fun b ↦
        measurableSet_le (measurable_prefixSum b m t) (measurable_prefixSum a m t)))

variable [Fintype ι]

/-- If every round before round `m * card ι` plays an allowed arm, every arm is played exactly `m`
times in these rounds. -/
theorem pullCount_mul_card_eq_of_forall_mem_etcArms
    (h : ∀ t < m * Fintype.card ι, (ω t).1 ∈ etcArms m t ω) (a : ι) :
    pullCount a (m * Fintype.card ι) ω = m := by
  have hplay : ∀ t, 0 ≤ t → t < 0 + #(univ : Finset ι) * m →
      (ω t).1 ∈ univ ∧ phaseCount (ω t).1 0 t ω < m := by
    intro t _ ht
    refine ⟨mem_univ _, ?_⟩
    rcases h t (by rwa [zero_add, card_univ, mul_comm] at ht) with h' | ⟨hall, -⟩
    · rwa [pullCount_eq_phaseCount] at h'
    · -- Before round `m * card ι`, some arm has fewer than `m` plays.
      obtain ⟨b, -, hb⟩ := exists_mem_phaseCount_lt (Nat.zero_le t) ht ω
      exact absurd (pullCount_eq_phaseCount b t ▸ hall b) (not_le.2 hb)
  simpa [pullCount_eq_phaseCount, mul_comm] using phaseCount_eq_of_forall_mem hplay (mem_univ a)

/-- If every round before round `m * card ι` plays an allowed arm, every arm has at least `m` plays
before any round `t ≥ m * card ι`. -/
theorem le_pullCount_of_forall_mem_etcArms
    (h : ∀ s < m * Fintype.card ι, (ω s).1 ∈ etcArms m s ω) (ht : m * Fintype.card ι ≤ t) (a : ι) :
    m ≤ pullCount a t ω :=
  (pullCount_mul_card_eq_of_forall_mem_etcArms h a).symm.le.trans (pullCount_mono a ω ht)

/-- If every round before round `m * card ι`, and the round `t` with `m * card ι ≤ t ≤ n`, play
allowed arms, the arm played in round `t` has, at horizon `n`, first `m` rewards of sum at least
that of every arm. -/
theorem prefixSum_le_prefixSum_of_forall_mem_etcArms
    (h : ∀ s < m * Fintype.card ι, (ω s).1 ∈ etcArms m s ω) (hmem : (ω t).1 ∈ etcArms m t ω)
    (ht : m * Fintype.card ι ≤ t) (htn : t ≤ n) (b : ι) :
    prefixSum b m n ω ≤ prefixSum (ω t).1 m n ω := by
  rcases hmem with h' | ⟨-, hmax⟩
  · exact absurd (le_pullCount_of_forall_mem_etcArms h ht _) (not_le.2 h')
  · rw [← prefixSum_eq_of_le_pullCount htn (le_pullCount_of_forall_mem_etcArms h ht b),
      ← prefixSum_eq_of_le_pullCount htn (le_pullCount_of_forall_mem_etcArms h ht _)]
    exact hmax b

end Arms

section Policy

variable [MeasurableSpace ι]

/-- The policy `π` is an explore-then-commit policy with `m` exploration plays: while some arm has
fewer than `m` plays it plays such an arm, and afterwards it plays an arm whose first `m` rewards
have the largest sum. The exploration order and the tie-breaking are arbitrary, and the condition
is imposed at every history, as in `TauCeti.Bandit.Policy.PlaysIn`. -/
def IsETC (m : ℕ) (π : Policy ι) : Prop :=
  π.PlaysIn (etcArms m)

/-- Unfolding `TauCeti.Bandit.IsETC`. -/
theorem isETC_iff {m : ℕ} {π : Policy ι} : IsETC m π ↔ π.PlaysIn (etcArms m) :=
  Iff.rfl

/-- Every policy is an explore-then-commit policy with no exploration plays. -/
@[simp]
theorem isETC_zero (π : Policy ι) : IsETC 0 π :=
  Policy.playsIn_iff.2 ⟨fun ω ↦ by simp, fun n ω ↦ by simp⟩

/-- With countably many arms, there is a deterministic explore-then-commit policy with `m`
exploration plays for every `m`. -/
theorem exists_isETC [Countable ι] [Nonempty ι] [MeasurableSingletonClass ι] (m : ℕ) :
    ∃ (a₀ : ι) (f : (n : ℕ) → ((_ : Iic n) → ι × ℝ) → ι) (hf : ∀ n, Measurable (f n)),
      IsETC m (Policy.deterministic a₀ f hf) :=
  Policy.exists_playsIn (etcArms_nonempty m) (dependsOn_etcArms m)
    (measurableSet_mem_etcArms m)

end Policy

section Regret

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
  {ν : ι → ProbabilityMeasure ℝ} {π : Policy ι} {c : ℝ≥0} {m n : ℕ}

-- The tail exponent of the comparison of two prefixes, in the form of the regret bound.
private lemma neg_sq_div_eq (g : ℝ) :
    -((m : ℝ) * g) ^ 2 / (2 * ((c * (2 * m) : ℝ≥0) : ℝ)) = -(m * g ^ 2) / (4 * c) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast,
    show ((m : ℝ) * g) ^ 2 = m * (m * g ^ 2) by ring,
    show (2 * ((c : ℝ) * (2 * m))) = m * (4 * c) by ring, neg_div, neg_div,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hm)]

/-- **Expected pull counts of explore-then-commit.** On a bandit whose centered reward laws are
`c`-sub-Gaussian, an explore-then-commit policy with `m` exploration plays plays the arm `a` at
most `m + (n - m K) exp (-m Δ_a² / (4 c))` times in expectation in the first `n ≥ m K` rounds,
where `K` is the number of arms and `Δ_a` the gap of `a`. -/
theorem IsETC.integral_pullCount_le
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hπ : IsETC m π) (hmn : m * Fintype.card ι ≤ n) (a : ι) :
    ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤
      m + ((n : ℝ) - m * Fintype.card ι) * Real.exp (-(m * gap ν a ^ 2) / (4 * c)) := by
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty (mean ν)
  have hgap : gap ν a = mean ν b - mean ν a := by rw [gap_def, hb]
  have hae : ∀ᵐ ω ∂banditLaw ν π, ∀ t, (ω t).1 ∈ etcArms m t ω := by
    rw [banditLaw_def]
    exact ae_forall_mem_of_playsIn _ hπ
  -- The event that the first `m` rewards of `a` beat those of the optimal arm `b`.
  let E := {ω | (m : ℝ) * gap ν a ≤ prefixNoise ν a m n ω - prefixNoise ν b m n ω}
  have hE : (banditLaw ν π).real E ≤ Real.exp (-(m * gap ν a ^ 2) / (4 * c)) :=
    ((hasSubgaussianMGF_prefixNoise_sub ν π a (hν a) b (hν b) m n).measure_ge_le
      (mul_nonneg m.cast_nonneg (gap_nonneg ν a))).trans_eq (by rw [neg_sq_div_eq])
  -- After exploration, every round that plays `a` lies in `E`.
  have hround (t : ℕ) (ht : t ∈ Ico (m * Fintype.card ι) n) :
      (banditLaw ν π).real ((fun ω ↦ (ω t).1) ⁻¹' {a}) ≤ (banditLaw ν π).real E := by
    obtain ⟨ht, htn⟩ := mem_Ico.1 ht
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae] with ω hω hωa
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hωa
    have hle := prefixSum_le_prefixSum_of_forall_mem_etcArms (fun s _ ↦ hω s) (hω t) ht htn.le b
    rw [hωa] at hle
    rw [Set.mem_ofPred_eq, prefixNoise_eq_sub, prefixNoise_eq_sub,
      min_eq_left (le_pullCount_of_forall_mem_etcArms (fun s _ ↦ hω s) (ht.trans htn.le) a),
      min_eq_left (le_pullCount_of_forall_mem_etcArms (fun s _ ↦ hω s) (ht.trans htn.le) b), hgap]
    linarith
  -- During exploration, `a` is played exactly `m` times.
  have hexplore : ∫ ω, (pullCount a (m * Fintype.card ι) ω : ℝ) ∂banditLaw ν π = m := by
    rw [integral_congr_ae (g := fun _ ↦ (m : ℝ)) ?_, integral_const, probReal_univ, one_smul]
    filter_upwards [hae] with ω hω
    rw [pullCount_mul_card_eq_of_forall_mem_etcArms (fun s _ ↦ hω s) a]
  rw [Measure.integral_pullCount, ← sum_range_add_sum_Ico _ hmn, ← Measure.integral_pullCount,
    hexplore]
  grw [sum_le_sum hround, hE]
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn, Nat.cast_mul]

/-- **Regret of explore-then-commit.** On a bandit with `K` arms whose centered reward laws are
`c`-sub-Gaussian, an explore-then-commit policy with `m` exploration plays has regret after
`n ≥ m K` rounds at most `m ∑ Δ_a + (n - m K) ∑ Δ_a exp (-m Δ_a² / (4 c))`, where `Δ_a` is the
gap of the arm `a`. -/
theorem etc_regret_le (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hπ : IsETC m π) (hmn : m * Fintype.card ι ≤ n) :
    regret ν π n ≤ m * ∑ a, gap ν a +
      ((n : ℝ) - m * Fintype.card ι) * ∑ a, gap ν a * Real.exp (-(m * gap ν a ^ 2) / (4 * c)) := by
  have hint (a : ι) : Integrable (fun x ↦ x) (ν a : Measure ℝ) := by
    simpa only [Pi.add_def, sub_add_cancel] using
      (hν a).integrable.add (integrable_const (mean ν a))
  rw [regret_eq_sum_gap_mul_integral_pullCount π hint, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  grw [hπ.integral_pullCount_le hν hmn a]
  · exact le_of_eq (by ring)
  · exact gap_nonneg ν a

end Regret

end TauCeti.Bandit
