/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Odds.LowerBound
public import TauCeti.Probability.OptimalStopping.Odds.Optimality
public import TauCeti.Probability.OptimalStopping.Secretary.Optimality
import TauCeti.Probability.Process.Filtration.Natural

/-!
# Worked examples of the odds theorem

Bruss's odds theorem (`TauCeti.isGreatest_integral_stoppedValue_lastSuccessReward`) says that the
largest probability of stopping on the last success among trials `0, …, n - 1` with success
probabilities `p j` is `oneSuccessProb p s n` with `s = oddsThreshold p n`. This file computes it in
three cases.

* *A die thrown ten times*, the gambler winning by stopping on the last six. Every throw has
  odds `1 / 5`, so the last five throws are needed to reach the sum `1`: the threshold is throw `5`
  (counting from `0`), and the value is `5 · (1 / 6) · (5 / 6) ^ 4 = 3125 / 7776`.
* *Uniform odds.* For `n` trials of success probability `1 / (n + 1)` the threshold is `0` and the
  value is `(n / (n + 1)) ^ n`, which is `1 / 2`, `4 / 9`, `27 / 64` for `n = 1, 2, 3`; these are
  the trials that make the lower bound `TauCeti.pow_le_oneSuccessProb_oddsThreshold` sharp.
* *The classical secretary problem.* Candidate `j` is relatively best with probability
  `1 / (j + 1)`, independently of the others, and the best candidate is the last relatively best
  one. The odds are `1 / j` for `j ≥ 1`, and candidate `0` is a certain success. For `n ≥ 2` the
  odds threshold is the largest `k ≥ 1` with `1 / k + ⋯ + 1 / (n - 1) ≥ 1`, and the value is
  `TauCeti.secretaryValue n` (`TauCeti.secretaryValue_eq_oneSuccessProb_oddsThreshold`). The
  thresholds for `n = 1, …, 10` are `0, 1, 1, 1, 2, 2, 2, 3, 3, 3`, one less than the least optimal
  secretary thresholds except at `n = 2`: there the odds rule starts at candidate `1`, while the
  least optimal threshold rule takes candidate `0`, and both win with probability `1 / 2`.

The small cases of the odds theorem are recorded as well: with one trial the value is its success
probability; with `n = 2` and probabilities `(1, 1 / 2)` the threshold is `1`, but stopping at
trial `0` wins equally often, so the optimal rule need not be unique; and with no trials no
stopping time stops before trial `0`.

## References

* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391, for the odds
  theorem and its examples.
* P. C. Allaart and J. A. Islas, *A sharp lower bound for choosing the maximum of an independent
  sequence*, arXiv:1511.02211v2 (2016), Theorem 2.2, for the uniform odds.
* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, for the secretary problem.
-/

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Examples

/-! ### A die thrown ten times -/

section Die

/-- Ten throws of a die, each showing a six with probability `1 / 6`: the odds of each throw are
`1 / 5`, so the odds threshold is throw `5`, the sixth throw. -/
public theorem oddsThreshold_die : oddsThreshold (fun _ ↦ (1 / 6 : ℝ)) 10 = 5 := by
  have hp : ∀ j < 10, (0 : ℝ) ≤ 1 / 6 ∧ (1 / 6 : ℝ) ≤ 1 := fun _ _ ↦ by norm_num
  have hodds (k : ℕ) : ∏ j ∈ Ico k 10, (1 - (1 / 6 : ℝ)) ≤ oneSuccessProb (fun _ ↦ 1 / 6) k 10 ↔
      1 ≤ ((10 - k : ℕ) : ℝ) / 5 := by
    rw [prod_le_oneSuccessProb_iff_one_le_sum_div fun _ _ ↦ by norm_num, sum_const,
      Nat.card_Ico, nsmul_eq_mul]
    norm_num [div_eq_mul_inv]
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_oddsThreshold ((hodds 5).2 (by norm_num)))
  have h6 := (hodds 6).1 ((le_oddsThreshold_iff hp (by norm_num)).1 h)
  norm_num at h6

/-- The value of the die problem: stopping on the first six among the last five throws wins with
probability `5 · (1 / 6) · (5 / 6) ^ 4 = (5 / 6) ^ 5 = 3125 / 7776`. -/
public theorem oneSuccessProb_oddsThreshold_die :
    oneSuccessProb (fun _ ↦ (1 / 6 : ℝ)) (oddsThreshold (fun _ ↦ (1 / 6 : ℝ)) 10) 10 =
      3125 / 7776 := by
  rw [oddsThreshold_die, oneSuccessProb_eq_prod_mul_sum_div fun _ _ ↦ by norm_num, prod_const,
    sum_const, Nat.card_Ico]
  norm_num

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **The die problem.** A die is thrown ten times, independently, each throw showing a six with
probability `1 / 6`, and the gambler sees every throw. Among all stopping times of the throws that
stop at one of the ten throws, the largest probability of stopping on the last six is
`3125 / 7776`. -/
example (hX : ∀ i, StronglyMeasurable (X i)) (hindep : iIndepFun (fun i : Fin 10 ↦ X i) μ)
    (hsix : ∀ j < 10, μ.real {ω | X j ω = 6} = 1 / 6) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime (Filtration.natural X hX) τ ∧
        (∀ ω, τ ω < 10) ∧ μ[stoppedValue (lastSuccessReward 10 fun j ↦ {ω | X j ω = 6}) τ] = x}
      (3125 / 7776) := by
  have := hindep.isProbabilityMeasure
  have h := isGreatest_integral_stoppedValue_lastSuccessReward (p := fun _ ↦ 1 / 6)
    (Filtration.stronglyAdapted_natural hX).adapted (measurableSet_singleton 6)
    (fun i hi ↦ hindep.indep_comap_natural_of_lt_of_lt hX i.lt_succ_self hi)
    (fun j hj ↦ by simpa using (hsix j hj).symm) (by norm_num)
  simpa only [Set.mem_singleton_iff, oneSuccessProb_oddsThreshold_die, Nat.cast_ofNat] using h

/-- The optimal rule of the die problem: stop on the first six from the sixth throw (throw `5`) on,
or at the last throw if there is none. -/
example (hX : ∀ i, StronglyMeasurable (X i)) (hindep : iIndepFun (fun i : Fin 10 ↦ X i) μ)
    (hsix : ∀ j < 10, μ.real {ω | X j ω = 6} = 1 / 6) :
    μ[stoppedValue (lastSuccessReward 10 fun j ↦ {ω | X j ω = 6})
        fun ω ↦ ((Function.hittingBtwn (X · ω) {6} 5 9 : ℕ) : WithTop ℕ)] = 3125 / 7776 := by
  have := hindep.isProbabilityMeasure
  have h := integral_stoppedValue_lastSuccessReward_hittingBtwn_oddsThreshold
    (p := fun _ ↦ 1 / 6) (Filtration.stronglyAdapted_natural hX).adapted
    (measurableSet_singleton 6)
    (fun i hi ↦ hindep.indep_comap_natural_of_lt_of_lt hX i.lt_succ_self hi)
    (fun j hj ↦ by simpa using (hsix j hj).symm)
  rw [oneSuccessProb_oddsThreshold_die, oddsThreshold_die] at h
  simpa only [Set.mem_singleton_iff, Nat.reduceSub] using h

end Die

/-! ### Uniform odds -/

-- One, two and three trials of success probability `1 / (n + 1)`.
example : oneSuccessProb (fun _ ↦ 1 / 2) (oddsThreshold (fun _ ↦ (1 / 2 : ℝ)) 1) 1 = 1 / 2 ∧
    oneSuccessProb (fun _ ↦ 1 / 3) (oddsThreshold (fun _ ↦ (1 / 3 : ℝ)) 2) 2 = 4 / 9 ∧
    oneSuccessProb (fun _ ↦ 1 / 4) (oddsThreshold (fun _ ↦ (1 / 4 : ℝ)) 3) 3 = 27 / 64 := by
  have h1 := oneSuccessProb_oddsThreshold_one_div_add_one (n := 1) one_ne_zero
  have h2 := oneSuccessProb_oddsThreshold_one_div_add_one (n := 2) two_ne_zero
  have h3 := oneSuccessProb_oddsThreshold_one_div_add_one (n := 3) three_ne_zero
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

-- With no trials the value is `0`, not `(0 / 1) ^ 0 = 1`.
example : oneSuccessProb (fun _ ↦ (1 : ℝ)) (oddsThreshold (fun _ ↦ (1 : ℝ)) 0) 0 = 0 ∧
    ((0 : ℝ) / (0 + 1)) ^ 0 = 1 := by
  simp

/-! ### The secretary problem as an odds problem -/

section Secretary

/-- For `k ≥ 1`, the odds threshold of the secretary problem, with success probabilities
`1 / (j + 1)`, is at least `k` exactly when `1 / k + ⋯ + 1 / (n - 1) ≥ 1`: trial `j ≥ 1` has odds
`1 / j`. -/
public theorem le_oddsThreshold_inv_add_one_iff {n k : ℕ} (hk : k ≠ 0) :
    k ≤ oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) n ↔ 1 ≤ ∑ j ∈ Ico k n, ((j : ℝ))⁻¹ := by
  have hpos (j : ℕ) (hj : j ∈ Ico k n) : (0 : ℝ) < j := by
    have := (mem_Ico.1 hj).1
    exact_mod_cast (by omega : 0 < j)
  rw [le_oddsThreshold_iff (fun j _ ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩) hk,
    prod_le_oneSuccessProb_iff_one_le_sum_div fun j hj ↦ inv_lt_one_of_one_lt₀ (by
      linarith [hpos j hj])]
  refine iff_of_eq (congrArg _ (sum_congr rfl fun j hj ↦ ?_))
  have := (hpos j hj).ne'
  field_simp
  simpa using this

/-- The odds thresholds of the secretary problem for one to ten candidates. -/
public theorem oddsThreshold_inv_add_one_table :
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 1 = 0 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 2 = 1 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 3 = 1 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 4 = 1 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 5 = 2 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 6 = 2 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 7 = 2 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 8 = 3 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 9 = 3 ∧
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 10 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- With one candidate the threshold is below `1`.
    exact Nat.lt_one_iff.1 (oddsThreshold_lt one_ne_zero)
  all_goals
    refine le_antisymm (le_of_not_gt fun h ↦ ?_) ?_
    · have h' := (le_oddsThreshold_inv_add_one_iff (Nat.succ_ne_zero _)).1 h
      norm_num [sum_Ico_succ_top] at h'
    · rw [le_oddsThreshold_inv_add_one_iff (by norm_num)]
      norm_num [sum_Ico_succ_top]

-- Apart from two candidates, the odds rule starts at the same candidate as the least optimal
-- threshold rule, which passes over one candidate fewer than its threshold.
example : ∀ n ∈ Set.Icc 1 10, n ≠ 2 →
    oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) n + 1 = secretaryThreshold n := by
  rintro n ⟨hn, hn'⟩ h2
  have h := oddsThreshold_inv_add_one_table
  interval_cases n
  · simp [h]
  · contradiction
  all_goals
    refine le_antisymm (Nat.succ_le_of_lt ?_) ?_ <;> simp only [h] <;>
    first
    | rw [lt_secretaryThreshold_iff (by norm_num)]; norm_num [sum_Icc_succ_top]
    | rw [secretaryThreshold_le_iff (by norm_num)]; norm_num [sum_Icc_succ_top]

-- With two candidates the odds rule starts at candidate `1`, while the least optimal threshold
-- rule takes candidate `0`; both win with probability `1 / 2`.
example : oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 2 = 1 ∧ secretaryThreshold 2 = 1 ∧
    thresholdWinProb 2 (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 2 + 1) = 1 / 2 ∧
    thresholdWinProb 2 (secretaryThreshold 2) = 1 / 2 := by
  have ht : secretaryThreshold 2 = 1 :=
    le_antisymm ((secretaryThreshold_le_iff le_rfl).2 (by norm_num)) (one_le_secretaryThreshold 2)
  refine ⟨oddsThreshold_inv_add_one_table.2.1, ht, ?_, ?_⟩
  · rw [oddsThreshold_inv_add_one_table.2.1, thresholdWinProb_self]
    norm_num
  · rw [ht, thresholdWinProb_one]
    norm_num

/-- The values of the odds problem with success probabilities `1 / (j + 1)` for one to ten
trials, which are the values of the secretary problem. -/
public theorem oneSuccessProb_oddsThreshold_inv_add_one_table :
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 1) 1 =
      1 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 2) 2 =
      1 / 2 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 3) 3 =
      1 / 2 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 4) 4 =
      11 / 24 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 5) 5 =
      13 / 30 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 6) 6 =
      77 / 180 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 7) 7 =
      29 / 70 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 8) 8 =
      459 / 1120 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 9) 9 =
      341 / 840 ∧
    oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹) (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) 10) 10 =
      3349 / 8400 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := oddsThreshold_inv_add_one_table
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ← thresholdWinProb_add_one_eq_oneSuccessProb]
  norm_num [thresholdWinProb_of_ne_one, sum_Icc_succ_top]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ} {R : ℕ → Ω → ℕ}

/-- **The odds rule solves the secretary problem.** For measurable relative ranks of `n`
candidates in uniformly random order, the rule that takes the first relatively best candidate
from the odds threshold of the success probabilities `1 / (j + 1)` on (the last candidate if there
is none) selects the best candidate with probability `secretaryValue n`, the largest possible
(`TauCeti.secretary_isGreatest`). -/
example (hR : ∀ i, Measurable (R i)) (h : IsRelativeRanks μ n R) :
    ∫ ω, stoppedValue (secretaryReward n R) (fun ω ↦
      ((Function.hittingBtwn (R · ω) {0} (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) n) (n - 1) :
        ℕ) : WithTop ℕ)) ω ∂μ = secretaryValue n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [stoppedValue, secretaryReward_def]
  have hrule := integral_stoppedValue_thresholdRule
    (r := oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) n + 1)
    (fun i _ ↦ (measurableSet_eq_fun (hR i) measurable_const).nullMeasurableSet) h
    (Nat.le_add_left 1 _) (Nat.lt_iff_add_one_le.mp (oddsThreshold_lt hn))
  rw [thresholdWinProb_add_one_eq_oneSuccessProb, ← secretaryValue_eq_oneSuccessProb_oddsThreshold,
    funext (thresholdRule_apply (n := n) (R := R)), Nat.add_sub_cancel] at hrule
  exact hrule

end Secretary

/-! ### Small cases of the odds theorem -/

section SmallCases

-- With a single trial the threshold is `0` and the value is the success probability.
example (p : ℕ → ℝ) : oddsThreshold p 1 = 0 ∧ oneSuccessProb p (oddsThreshold p 1) 1 = p 0 := by
  have h : oddsThreshold p 1 = 0 := Nat.lt_one_iff.1 (oddsThreshold_lt one_ne_zero)
  exact ⟨h, by rw [h, oneSuccessProb_self_add_one]⟩

/-- The success probabilities `(1, 1 / 2)` of two trials. -/
private noncomputable def certainThenHalf (j : ℕ) : ℝ := if j = 0 then 1 else 1 / 2

-- With success probabilities `(1, 1 / 2)` the threshold is `1` and the value is `1 / 2`, but
-- the rule from trial `0`, which stops at once on the certain success, wins equally often.
example : oddsThreshold certainThenHalf 2 = 1 ∧
    oneSuccessProb certainThenHalf (oddsThreshold certainThenHalf 2) 2 = 1 / 2 ∧
    oneSuccessProb certainThenHalf 0 2 = 1 / 2 := by
  have h : oddsThreshold certainThenHalf 2 = 1 := by
    refine le_antisymm (Nat.lt_succ_iff.1 (oddsThreshold_lt two_ne_zero)) (le_oddsThreshold ?_)
    norm_num [certainThenHalf, oneSuccessProb_def]
  refine ⟨h, ?_, ?_⟩
  · rw [h, oneSuccessProb_of_lt one_lt_two]
    norm_num [certainThenHalf]
  · rw [oneSuccessProb_of_lt two_pos, show Ico 1 2 = {1} by decide]
    norm_num [certainThenHalf]

-- With no trials no stopping time stops before trial `0`, so there is no value.
example {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝓕 : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} [Nonempty Ω] :
    {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime 𝓕 τ ∧ (∀ ω, τ ω < (0 : ℕ)) ∧
      μ[stoppedValue Z τ] = x} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨τ, _, hτ, _⟩ ↦ ?_
  have h := hτ (Classical.arbitrary Ω)
  simp at h

end SmallCases

end TauCeti.Examples
