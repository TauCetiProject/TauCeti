/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic

/-!
# Gap-free regret bounds from bounds on the pull counts

A gap-dependent analysis of a bandit policy bounds the expected number of plays of every
suboptimal arm `a` by `A + B / Δ_a²`, where `Δ_a` is the gap of `a`. Such a bound blows up as
`Δ_a → 0`, but arms with small gaps cost little regret per play. Splitting the arms at a threshold
`Δ` and optimizing over `Δ` turns the per-arm bounds into a bound on the regret that does not
depend on the gaps beyond their sum. The per-arm bound of the upper confidence bound policy with
confidence level `1 / n²` on a `c`-sub-Gaussian bandit has this form with `A = 3` and
`B = 16 c log n`, and then the regret bound reads `8 √(c n K log n) + 3 Σ_a Δ_a`.

## Main statements

* `TauCeti.Bandit.regret_le_mul_add_div_add_of_integral_pullCount_le`: for every threshold
  `Δ > 0`, `regret ν π n ≤ n Δ + K B / Δ + A Σ_a Δ_a`, assuming the per-arm bound only for the
  arms of gap at least `Δ`.
* `TauCeti.Bandit.regret_le_two_mul_sqrt_add_of_integral_pullCount_le`: the optimized form
  `regret ν π n ≤ 2 √(B n K) + A Σ_a Δ_a`.

Here `K` is the number of arms, and both statements assume that every arm has a finite mean and
that `E[pullCount a n] ≤ A + B / Δ_a²`, with `A ≥ 0`, for every arm `a` with `Δ_a > 0` (with
`Δ_a ≥ Δ` in the first); the first also assumes `B ≥ 0`.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Theorem 7.2 and its proof, and the
  last display of the proof of Theorem 7.1 for the per-arm bound of the upper confidence bound
  policy.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
  [DecidableEq ι] {ν : ι → ProbabilityMeasure ℝ} (π : Policy ι) {n : ℕ} {A B : ℝ}

/-- **Regret at a threshold.** Let `Δ > 0` be a threshold. If every arm has a finite mean and
every arm `a` of gap `Δ_a ≥ Δ` has expected pull count `E[pullCount a n] ≤ A + B / Δ_a²` with
`A, B ≥ 0`, then the regret after `n` rounds is at most `n Δ + K B / Δ + A Σ_a Δ_a`, where `K` is
the number of arms. -/
theorem regret_le_mul_add_div_add_of_integral_pullCount_le
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ a, Δ ≤ gap ν a → ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤ A + B / gap ν a ^ 2) :
    regret ν π n ≤ n * Δ + Fintype.card ι * B / Δ + A * ∑ a, gap ν a := by
  -- Each arm contributes at most `Δ E[pullCount a n] + (A Δ_a + B / Δ)`.
  have harm (a : ι) : gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤
      Δ * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π + (A * gap ν a + B / Δ) := by
    have hE : 0 ≤ ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hg := gap_nonneg ν a
    rcases lt_or_ge (gap ν a) Δ with hgΔ | hgΔ
    · have h1 := mul_le_mul_of_nonneg_right hgΔ.le hE
      have h2 : 0 ≤ A * gap ν a + B / Δ := by positivity
      linarith
    · have hg0 : 0 < gap ν a := hΔ.trans_le hgΔ
      have h1 := mul_le_mul_of_nonneg_left (h a hgΔ) hg
      have h2 : gap ν a * (A + B / gap ν a ^ 2) = A * gap ν a + B / gap ν a := by
        field_simp
      have h3 : B / gap ν a ≤ B / Δ := div_le_div_of_nonneg_left hB hΔ hgΔ
      have h4 : 0 ≤ Δ * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π := by positivity
      linarith
  rw [regret_eq_sum_gap_mul_integral_pullCount π hν]
  calc ∑ a, gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π
      ≤ ∑ a, (Δ * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π + (A * gap ν a + B / Δ)) :=
        sum_le_sum fun a _ ↦ harm a
    _ = n * Δ + Fintype.card ι * B / Δ + A * ∑ a, gap ν a := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, Measure.sum_integral_pullCount,
          ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **Gap-free regret bound.** If every arm has a finite mean and every arm `a` of positive gap
has expected pull count `E[pullCount a n] ≤ A + B / Δ_a²` with `A ≥ 0`, then the regret after `n`
rounds is at most `2 √(B n K) + A Σ_a Δ_a`, where `K` is the number of arms. -/
theorem regret_le_two_mul_sqrt_add_of_integral_pullCount_le
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ)) (hA : 0 ≤ A)
    (h : ∀ a, 0 < gap ν a → ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π ≤ A + B / gap ν a ^ 2) :
    regret ν π n ≤ 2 * √(B * n * Fintype.card ι) + A * ∑ a, gap ν a := by
  have hsum : 0 ≤ A * ∑ a, gap ν a := mul_nonneg hA (sum_nonneg fun a _ ↦ gap_nonneg ν a)
  rcases le_or_gt B 0 with hB | hB
  · -- For `B ≤ 0` every arm of positive gap has expected pull count at most `A`.
    rw [regret_eq_sum_gap_mul_integral_pullCount π hν, mul_sum]
    refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum fun a _ ↦ ?_)
    rcases (gap_nonneg ν a).eq_or_lt with ha | ha
    · simp [← ha]
    · rw [mul_comm A]
      refine mul_le_mul_of_nonneg_left ((h a ha).trans ?_) ha.le
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hB (by positivity))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [regret_zero]
    positivity
  -- For `B > 0` and `n > 0`, take the threshold `Δ = √(B n K) / n`.
  set s := √(B * n * Fintype.card ι)
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s * s = B * n * Fintype.card ι := Real.mul_self_sqrt (by positivity)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hΔ : 0 < s / n := by positivity
  have key := regret_le_mul_add_div_add_of_integral_pullCount_le π hν hA hB.le hΔ
    fun a ha ↦ h a (hΔ.trans_le ha)
  have e1 : n * (s / n) = s := by field_simp
  have e2 : Fintype.card ι * B / (s / n) = s := by
    rw [div_div_eq_mul_div, div_eq_iff hs.ne', hss]
    ring
  linarith

end TauCeti.Bandit
