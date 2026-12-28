/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.Secretary.OptimalThreshold
public import TauCeti.Probability.OptimalStopping.Odds.Threshold
public import TauCeti.Probability.OptimalStopping.Secretary.ThresholdRule
import TauCeti.Probability.OptimalStopping.Odds.Optimality

/-!
# The optimal winning probability in the secretary problem

For `n ≥ 1` candidates with measurable, independent relative ranks uniform on their respective
ranges, the best chance of selecting the best candidate using only ranks observed so far is
`TauCeti.secretaryValue n`. The rule that skips the first `TauCeti.secretaryThreshold n - 1`
candidates and takes the next record (or the last candidate if no record follows) attains it.

The best candidate is the last record. Bruss's odds theorem gives an optimal threshold rule
even when the whole rank is observed at each step. The increments of
`TauCeti.thresholdWinProb` identify the least optimal threshold, allowing for ties.

## Main results

* For `n ≥ 1`, `TauCeti.isGreatest_thresholdWinProb` gives the maximum over thresholds in
  `[1, n]` and `TauCeti.isLeast_secretaryThreshold` identifies the first to attain it.
* `TauCeti.le_oddsThreshold_inv_add_one_iff`: for `k ≥ 1`, the odds threshold for the success
  probabilities `1 / (j + 1)` is at least `k` exactly when `1 / k + ⋯ + 1 / (n - 1) ≥ 1`.
* `TauCeti.secretaryValue_eq_oneSuccessProb_oddsThreshold`: the value is that of the odds problem
  with success probabilities `1 / (j + 1)`.
* `TauCeti.secretary_isGreatest` gives the maximum expected reward over stopping times of the
  rank filtration that stop before `n` everywhere, for `n ≥ 1`.
* `TauCeti.integral_stoppedValue_thresholdRule_secretaryThreshold` evaluates the expected
  reward of the maximizing rule under the rank law when the record events at indices
  `secretaryThreshold n - 1 ≤ i < n` are null-measurable.
* `TauCeti.secretaryValue_mem_Icc` bounds the value between `(t - 1) / n` and `t / n` for the
  least optimal threshold `t` when `n ≥ 1`. At `n = 0` the value is zero.
* `TauCeti.tendsto_secretaryValue` gives the limiting probability `1 / e`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, equations (3) and (4)
  and the asymptotic approximation on pp. 2.3–2.4.
* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391, Theorem 1.
* R. Dendievel, *New developments of the odds theorem*, arXiv:1212.1391 (2012), Theorem 1,
  for the case of a certain success, as at the first candidate.
-/

public section

open Filter Finset MeasureTheory Topology

namespace TauCeti

/-- The winning probability at the least optimal threshold for `n ≥ 1` candidates.
With no candidates the formula gives zero. -/
noncomputable def secretaryValue (n : ℕ) : ℝ :=
  thresholdWinProb n (secretaryThreshold n)

/-- The value in terms of the threshold rule's winning probability. -/
theorem secretaryValue_def (n : ℕ) :
    secretaryValue n = thresholdWinProb n (secretaryThreshold n) :=
  (rfl)

/-- With no candidates the value is zero. -/
@[simp]
theorem secretaryValue_zero : secretaryValue 0 = 0 := by
  simp [secretaryValue_def]

/-- A single candidate is certain to win. -/
@[simp]
theorem secretaryValue_one : secretaryValue 1 = 1 := by
  simp [secretaryValue_def]

/-- Raising the threshold strictly improves the winning probability up to the first optimum. -/
theorem strictMonoOn_thresholdWinProb (n : ℕ) :
    StrictMonoOn (thresholdWinProb n) (Set.Icc 1 (secretaryThreshold n)) := by
  refine strictMonoOn_of_lt_add_one Set.ordConnected_Icc fun r _ hr hs ↦ ?_
  have hrt : r < secretaryThreshold n := Nat.lt_iff_add_one_le.mpr hs.2
  have hn : n ≠ 0 := by
    rintro rfl
    rw [secretaryThreshold_zero] at hrt
    exact hrt.not_ge hr.1
  rw [← sub_pos, thresholdWinProb_add_one_sub hr.1 (hrt.le.trans (secretaryThreshold_le hn))]
  exact div_pos (sub_pos.mpr ((lt_secretaryThreshold_iff hr.1).mp hrt))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

/-- Raising the threshold beyond the first optimum cannot improve the winning probability. -/
theorem antitoneOn_thresholdWinProb (n : ℕ) :
    AntitoneOn (thresholdWinProb n) (Set.Icc (secretaryThreshold n) n) := by
  refine antitoneOn_of_add_one_le Set.ordConnected_Icc fun r _ hr _ ↦ ?_
  have hr1 := (one_le_secretaryThreshold n).trans hr.1
  rw [← sub_nonpos, thresholdWinProb_add_one_sub hr1 hr.2]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((secretaryThreshold_le_iff hr1).mp hr.1))
    (Nat.cast_nonneg _)

variable {n : ℕ}

/-- For a nonempty pool, `secretaryThreshold n` is the first admissible threshold attaining
`secretaryValue n`. Later thresholds can tie it, as happens for two candidates. -/
theorem isLeast_secretaryThreshold (hn : n ≠ 0) :
    IsLeast {r ∈ Set.Icc 1 n | thresholdWinProb n r = secretaryValue n} (secretaryThreshold n) := by
  have ht := one_le_secretaryThreshold n
  rw [secretaryValue_def]
  refine ⟨⟨⟨ht, secretaryThreshold_le hn⟩, rfl⟩, ?_⟩
  rintro r ⟨⟨hr, _⟩, heq⟩
  exact le_of_not_gt fun h ↦
    ((strictMonoOn_thresholdWinProb n) ⟨hr, h.le⟩ ⟨ht, le_rfl⟩ h).ne heq

/-- For a nonempty pool, the largest winning probability among thresholds in `[1, n]`
is `secretaryValue n`. -/
theorem isGreatest_thresholdWinProb (hn : n ≠ 0) :
    IsGreatest (thresholdWinProb n '' Set.Icc 1 n) (secretaryValue n) := by
  obtain ⟨ht, hval⟩ := (isLeast_secretaryThreshold hn).1
  refine ⟨⟨_, ht, hval⟩, ?_⟩
  rw [← hval]
  rintro _ ⟨r, hr, rfl⟩
  exact isMaxOn_iff.mp (isMaxOn_Icc_of_mono_anti (strictMonoOn_thresholdWinProb n).monotoneOn
    (antitoneOn_thresholdWinProb n)) r hr

/-- For `k ≥ 1`, the odds threshold of the secretary problem, with success probabilities
`1 / (j + 1)`, is at least `k` exactly when `1 / k + ⋯ + 1 / (n - 1) ≥ 1`: trial `j ≥ 1` has odds
`1 / j`. -/
theorem le_oddsThreshold_inv_add_one_iff {k : ℕ} (hk : k ≠ 0) :
    k ≤ oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) n ↔ 1 ≤ ∑ j ∈ Ico k n, ((j : ℝ))⁻¹ := by
  rw [le_oddsThreshold_iff_one_le_sum_div
    (fun j _ ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩)
    (fun j hj ↦ inv_lt_one_of_one_lt₀ (by
      exact_mod_cast (by have := (mem_Ico.1 hj).1; omega : 1 < j + 1))) hk]
  simp only [inv_add_one_div_one_sub_inv_add_one]

/-- **The secretary problem as an odds problem.** The value of the secretary problem with `n`
candidates is the value of Bruss's odds problem for trials of success probabilities `1 / (j + 1)`,
the probabilities that candidate `j` is relatively best: the probability of exactly one success
from the odds threshold on. -/
theorem secretaryValue_eq_oneSuccessProb_oddsThreshold (n : ℕ) :
    secretaryValue n = oneSuccessProb (fun j ↦ ((j : ℝ) + 1)⁻¹)
      (oddsThreshold (fun j ↦ ((j : ℝ) + 1)⁻¹) n) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hp (j : ℕ) (_ : j < n) : 0 ≤ ((j : ℝ) + 1)⁻¹ ∧ ((j : ℝ) + 1)⁻¹ ≤ 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  refine le_antisymm ?_ ?_
  · -- The least optimal threshold rule starts at trial `secretaryThreshold n - 1`.
    rw [secretaryValue_def, ← Nat.sub_add_cancel (one_le_secretaryThreshold n),
      thresholdWinProb_add_one_eq_oneSuccessProb]
    exact oneSuccessProb_le_oneSuccessProb_oddsThreshold hp _
  · -- The odds rule is the threshold rule with threshold `oddsThreshold + 1`.
    rw [← thresholdWinProb_add_one_eq_oneSuccessProb]
    exact (isGreatest_thresholdWinProb hn).2
      ⟨_, ⟨Nat.le_add_left 1 _, Nat.lt_iff_add_one_le.mp (oddsThreshold_lt hn)⟩, rfl⟩

section StoppingTimes

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {R : ℕ → Ω → ℕ}

/-- Under the relative rank law, the rule with threshold `secretaryThreshold n` earns
`secretaryValue n` in expectation if the record events in its search interval are
null-measurable. At horizon zero the interval is empty and the reward vanishes. -/
theorem integral_stoppedValue_thresholdRule_secretaryThreshold
    (hR : ∀ i ∈ Ico (secretaryThreshold n - 1) n, NullMeasurableSet {ω | R i ω = 0} μ)
    (h : IsRelativeRanks μ n R) :
    ∫ ω, stoppedValue (secretaryReward n R) (thresholdRule n (secretaryThreshold n) R) ω ∂μ =
      secretaryValue n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [stoppedValue, secretaryReward_def]
  rw [secretaryValue_def]
  exact integral_stoppedValue_thresholdRule hR h (one_le_secretaryThreshold n)
    (secretaryThreshold_le hn)

/-- For a nonempty pool with measurable ranks satisfying `IsRelativeRanks`, the greatest
expected reward over stopping times of the rank filtration that stop before `n` everywhere
is `secretaryValue n`.
The rule with threshold `secretaryThreshold n` attains it
(`TauCeti.integral_stoppedValue_thresholdRule_secretaryThreshold`). -/
theorem secretary_isGreatest (hR : ∀ i, Measurable (R i)) (h : IsRelativeRanks μ n R)
    (hn : n ≠ 0) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime (rankFiltration R hR) τ ∧
      (∀ ω, τ ω < n) ∧ ∫ ω, stoppedValue (secretaryReward n R) τ ω ∂μ = x} (secretaryValue n) := by
  refine ⟨⟨_, isStoppingTime_thresholdRule hR, fun ω ↦ ?_,
    integral_stoppedValue_thresholdRule_secretaryThreshold
      (fun i _ ↦ (measurableSet_eq_fun (hR i) measurable_const).nullMeasurableSet) h⟩, ?_⟩
  · exact (thresholdRule_le ω).trans_lt (Nat.cast_lt.mpr (by omega))
  rintro _ ⟨τ, hτ, hτn, rfl⟩
  have := h.isProbabilityMeasure
  have ha : Adapted (rankFiltration R hR) R := fun _ ↦ measurable_rankFiltration hR le_rfl
  have hf := fun i (hi : i + 1 < n) ↦ h.indep_comap_rankFiltration hR i.lt_succ_self hi
  let p (j : ℕ) := ((j : ℝ) + 1)⁻¹
  -- The odds rule starts at trial s, which corresponds to secretary threshold s + 1.
  let s := oddsThreshold p n
  have hs : s + 1 ∈ Set.Icc 1 n := ⟨Nat.succ_pos _, Nat.lt_iff_add_one_le.mp (oddsThreshold_lt hn)⟩
  refine le_trans ?_ ((isGreatest_thresholdWinProb hn).2 (Set.mem_image_of_mem _ hs))
  rw [thresholdWinProb_add_one_eq_oneSuccessProb, funext (secretaryReward_def n R)]
  have hbound := integral_stoppedValue_lastSuccessReward_le (p := p) (τ := τ)
    ha (measurableSet_singleton 0) hf
  simp only [Set.mem_singleton_iff] at hbound
  exact hbound (fun j hj ↦ (h.measureReal_rank_eq hj (Nat.zero_le j)).symm) hτ hτn

end StoppingTimes

/-- The optimal winning probability lies between the fraction of candidates passed over
and that fraction plus `1 / n`. At `n = 0` the interval reduces to `{0}`. -/
theorem secretaryValue_mem_Icc (n : ℕ) :
    secretaryValue n ∈ Set.Icc (((secretaryThreshold n : ℝ) - 1) / n)
      ((secretaryThreshold n : ℝ) / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [secretaryValue_def, Set.mem_Icc]
  rcases (one_le_secretaryThreshold n).eq_or_lt with ht | ht
  · simp [← ht]
  have hpos : 0 < (secretaryThreshold n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast ht)
  have hnn := div_nonneg hpos.le (Nat.cast_nonneg (α := ℝ) n)
  rw [thresholdWinProb_of_ne_one ht.ne']
  constructor
  · -- The tail one step before the threshold exceeds one.
    have hprev := (lt_secretaryThreshold_iff (n := n) (r := secretaryThreshold n - 1)
      (by omega)).mp (by omega)
    rw [Nat.sub_add_cancel ht.le] at hprev
    exact le_mul_of_one_le_right hnn hprev.le
  · -- The first summand contributes 1 / n and the remaining tail is at most one.
    have htail := (secretaryThreshold_le_iff (n := n) ht.le).mp le_rfl
    rw [← add_sum_Ioc_eq_sum_Icc (secretaryThreshold_le hn), ← Icc_add_one_left_eq_Ioc]
    refine (mul_le_mul_of_nonneg_left (add_le_add_right htail _) hnn).trans ?_
    apply le_of_eq
    field_simp
    ring

/-- The optimal winning probability in the secretary problem tends to `1 / e`. -/
theorem tendsto_secretaryValue : Tendsto secretaryValue atTop (𝓝 (Real.exp (-1))) := by
  have hlo : Tendsto (fun n : ℕ ↦ ((secretaryThreshold n : ℝ) - 1) / n) atTop
      (𝓝 (Real.exp (-1))) := by
    simpa only [sub_div, sub_zero] using
      tendsto_secretaryThreshold_div.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  exact hlo.squeeze tendsto_secretaryThreshold_div (fun n ↦ (secretaryValue_mem_Icc n).1)
    (fun n ↦ (secretaryValue_mem_Icc n).2)

end TauCeti
