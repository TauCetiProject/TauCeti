/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.PrefixSum

/-!
# Uniform allocation for best-arm identification

Uniform allocation is the simplest way to look for the best of `K` arms with a fixed budget: play
every arm `m` times, in any order, and recommend an arm whose rewards have the largest sum. The
recommendation errs when the recommended arm has a positive gap. This file bounds the probability
of error on a bandit whose centered reward laws are sub-Gaussian with variance proxy `c` by the
sum over the suboptimal arms `a` of `exp (-m Δ_a² / (4 c))`, where `Δ_a` is the gap of `a`.

Uniform allocation is a condition on a policy and a recommendation, `IsUniformAllocation m π ψ`,
and not an algorithm: the order of the plays may depend on the past rewards, and ties between the
sums may be broken in any way, even depending on the whole trajectory. The recommendation need not
be measurable, since its error event is only bounded from above.

## Main definitions

* `TauCeti.Bandit.IsUniformAllocation m π ψ`: in the first `K m` rounds the policy `π` plays only
  arms with fewer than `m` plays, and `ψ` recommends an arm whose first `m` rewards have the
  largest sum.

## Main statements

* `TauCeti.Bandit.IsUniformAllocation.ae_pullCount_eq`: almost surely every arm is played exactly
  `m` times in the first `K m` rounds.
* `TauCeti.Bandit.IsUniformAllocation.ae_empMean_le`: almost surely the recommended arm has the
  largest empirical mean after these rounds.
* `TauCeti.Bandit.IsUniformAllocation.measureReal_eq_le`: the arm `a` is recommended with
  probability at most `exp (-m Δ_a² / (4 c))`.
* `TauCeti.Bandit.measureReal_gap_pos_le_of_isUniformAllocation`: the bound on the probability of
  error.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Section 33.3, the discussion of
  uniform exploration after (33.9), for variance proxy `1`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [MeasurableSpace ι]

/-- The policy `π` and the recommendation `ψ` are uniform allocation with `m` plays per arm: in
the first `K m` rounds, `K` being the number of arms, the policy plays only arms with fewer than
`m` plays, and `ψ` recommends an arm whose first `m` rewards have the largest sum. The order of
the plays, the later rounds and the choice between tied arms are arbitrary. -/
structure IsUniformAllocation (m : ℕ) (π : Policy ι) (ψ : (ℕ → ι × ℝ) → ι) : Prop where
  /-- In the first `K m` rounds the policy plays only arms with fewer than `m` plays. -/
  playsIn : π.PlaysIn fun t ω ↦ {a | t < Fintype.card ι * m → pullCount a t ω < m}
  /-- No arm has a larger sum of its first `m` rewards than the recommended arm. -/
  prefixSum_le : ∀ ω b, prefixSum b m (Fintype.card ι * m) ω ≤
    prefixSum (ψ ω) m (Fintype.card ι * m) ω

/-- With no plays, every policy and every recommendation are uniform allocation. -/
@[simp]
theorem isUniformAllocation_zero (π : Policy ι) (ψ : (ℕ → ι × ℝ) → ι) :
    IsUniformAllocation 0 π ψ where
  playsIn := by simp [Policy.playsIn_iff]
  prefixSum_le := by simp

namespace IsUniformAllocation

variable [MeasurableSingletonClass ι] {m : ℕ} {π : Policy ι} {ψ : (ℕ → ι × ℝ) → ι}

/-- Under any Markov environment, uniform allocation almost surely plays every arm exactly `m`
times in the first `K m` rounds. -/
theorem ae_pullCount_eq (h : IsUniformAllocation m π ψ) (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] :
    ∀ᵐ ω ∂envLaw ρ π, ∀ a, pullCount a (Fintype.card ι * m) ω = m := by
  filter_upwards [ae_forall_mem_of_playsIn ρ h.playsIn] with ω hω a
  have hcount := phaseCount_eq_of_forall_mem (A := univ) (u := 0) (T := m) (ω := ω)
    (fun t _ ht ↦ ⟨mem_univ _, by
      simpa only [pullCount_eq_phaseCount] using hω t (by simpa using ht)⟩) (mem_univ a)
  simpa only [zero_add, card_univ, ← pullCount_eq_phaseCount] using hcount

/-- Under any Markov environment, uniform allocation almost surely recommends an arm of largest
empirical mean after the first `K m` rounds. -/
theorem ae_empMean_le (h : IsUniformAllocation m π ψ) (ρ : ℕ → Kernel ι ℝ)
    [∀ t, IsMarkovKernel (ρ t)] :
    ∀ᵐ ω ∂envLaw ρ π, ∀ b, empMean b (Fintype.card ι * m) ω ≤
      empMean (ψ ω) (Fintype.card ι * m) ω := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  filter_upwards [h.ae_pullCount_eq ρ] with ω hω b
  have hb := h.prefixSum_le ω b
  rw [prefixSum_eq_empMean_mul_pullCount (hω b).le,
    prefixSum_eq_empMean_mul_pullCount (hω (ψ ω)).le, hω, hω] at hb
  exact le_of_mul_le_mul_right hb (Nat.cast_pos.2 hm)

variable [Nonempty ι] {ν : ι → ProbabilityMeasure ℝ} {c : ℝ≥0}

/-- On a bandit whose centered reward laws are `c`-sub-Gaussian, uniform allocation recommends the
arm `a` with probability at most `exp (-m Δ_a² / (4 c))`, where `Δ_a` is the gap of `a`. -/
theorem measureReal_eq_le (h : IsUniformAllocation m π ψ)
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) (a : ι) :
    (banditLaw ν π).real {ω | ψ ω = a} ≤ Real.exp (-(m * gap ν a ^ 2) / (4 * c)) := by
  -- Compare `a` with a fixed optimal arm `b`.
  obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' univ_nonempty (mean ν)
  have hgap : gap ν a = mean ν b - mean ν a := by rw [gap_def, hb]
  have hab : mean ν a ≤ mean ν b := sub_nonneg.1 (hgap ▸ gap_nonneg ν a)
  rw [hgap]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (measureReal_prefixSum_le_prefixSum_le ν π a (hν a) b (hν b) hab m (Fintype.card ι * m))
  rw [banditLaw_def]
  filter_upwards [h.ae_pullCount_eq fun _ ↦ rewardKernel ν] with ω hω hψ
  exact ⟨(hω a).ge, (hω b).ge, hψ ▸ h.prefixSum_le ω b⟩

end IsUniformAllocation

/-- **The probability of error of uniform allocation.** On a bandit whose centered reward laws are
`c`-sub-Gaussian, the arm recommended by uniform allocation with `m` plays per arm is suboptimal
with probability at most the sum of `exp (-m Δ_a² / (4 c))` over the arms `a` of gap
`Δ_a > 0`. Several arms may be optimal. -/
theorem measureReal_gap_pos_le_of_isUniformAllocation [MeasurableSingletonClass ι] [Nonempty ι]
    {ν : ι → ProbabilityMeasure ℝ} {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    {m : ℕ} {π : Policy ι} {ψ : (ℕ → ι × ℝ) → ι} (h : IsUniformAllocation m π ψ) :
    (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)} ≤
      ∑ a with 0 < gap ν a, Real.exp (-(m * gap ν a ^ 2) / (4 * c)) := by
  have hE : {ω | 0 < gap ν (ψ ω)} = ⋃ a ∈ ({a | 0 < gap ν a} : Finset ι), {ω | ψ ω = a} := by
    ext ω
    simp
  rw [hE]
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun a _ ↦ h.measureReal_eq_le hν a)

end TauCeti.Bandit
