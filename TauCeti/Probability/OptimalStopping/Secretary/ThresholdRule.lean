/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.OptimalStopping.Secretary.RelativeRanks
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Threshold rules for the secretary problem

A *threshold rule* with threshold `r` passes over the first `r - 1` candidates, numbered
`0, …, r - 2`, and stops at the first relatively best candidate after them, or at the last
candidate `n - 1` if there is none. It is the hitting time `TauCeti.thresholdRule n r R` of the
set `{0}` by the relative ranks between the times `r - 1` and `n - 1`, and so a stopping time of the
rank filtration.

When the candidates arrive in a uniformly random order (`TauCeti.IsRelativeRanks`) and
`1 ≤ r ≤ n`, the threshold rule selects the best candidate with probability
`TauCeti.thresholdWinProb n r`, which is `1 / n` for `r = 1` and
`(r - 1) / n * ∑_{k = r}^{n} 1 / (k - 1)` otherwise. The forced stop at the last candidate does not
change this probability: when it happens, the last candidate is not relatively best, and so not
the best of all. The increments `p (r + 1) - p r = (∑_{k = r + 1}^{n} 1 / (k - 1) - 1) / n` of
`p = TauCeti.thresholdWinProb n` hold for `1 ≤ r ≤ n`. For `r < n` they compare the winning
probabilities of the thresholds `r` and `r + 1`, and so locate the best threshold: they are positive
exactly while the tail sum exceeds `1`. Outside `1 ≤ r ≤ n`, `p r` is only a formula, not a winning
probability; in particular `p (n + 1) = 0`.

## Main definitions

* `TauCeti.thresholdRule n r R`: the first `i ∈ [r - 1, n - 1]` with `R i = 0`, and `n - 1` if
  there is none.
* `TauCeti.thresholdWinProb n r`: `1 / n` for `r = 1`, and `(r - 1) / n * ∑_{k = r}^{n} 1 / (k - 1)`
  otherwise.

## Main results

* `TauCeti.isStoppingTime_thresholdRule`: a threshold rule is a stopping time of the rank
  filtration.
* `TauCeti.integral_stoppedValue_thresholdRule`: for relative ranks of `n` candidates in uniformly
  random order and `1 ≤ r ≤ n`, the threshold rule with threshold `r` selects the best candidate
  with probability `TauCeti.thresholdWinProb n r`.
* `TauCeti.thresholdWinProb_add_one_sub`: the increments of `TauCeti.thresholdWinProb n`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, equation (3), p. 2.3.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n r : ℕ} {R : ℕ → Ω → ℕ}

/-- The threshold rule with threshold `r` for `n` candidates: the first candidate
`i ∈ [r - 1, n - 1]` that is relatively best (`R i = 0`), and the last candidate `n - 1` if there
is none. It passes over the candidates `0, …, r - 2`. -/
noncomputable def thresholdRule (n r : ℕ) (R : ℕ → Ω → ℕ) : Ω → WithTop ℕ :=
  fun ω ↦ (Function.hittingBtwn (R · ω) {0} (r - 1) (n - 1) : ℕ)

/-- The formula `1 / n` for `r = 1`, and `(r - 1) / n * ∑_{k = r}^{n} 1 / (k - 1)` otherwise. For
`1 ≤ r ≤ n` it is the probability that the threshold rule with threshold `r` selects the best of `n`
candidates (`TauCeti.integral_stoppedValue_thresholdRule`); outside this range it has no such
meaning. -/
noncomputable def thresholdWinProb (n r : ℕ) : ℝ :=
  if r = 1 then 1 / n else ((r : ℝ) - 1) / n * ∑ k ∈ Finset.Icc r n, 1 / ((k : ℝ) - 1)

/-- The threshold rule unfolded as a hitting time. -/
theorem thresholdRule_apply (ω : Ω) :
    thresholdRule n r R ω = (Function.hittingBtwn (R · ω) {0} (r - 1) (n - 1) : ℕ) :=
  (rfl)

/-- The threshold rule stops at the last candidate at the latest. -/
theorem thresholdRule_le (ω : Ω) : thresholdRule n r R ω ≤ (n - 1 : ℕ) := by
  rw [thresholdRule_apply, Nat.cast_le]
  exact Function.hittingBtwn_le _ _ _ _

/-- The threshold rule with threshold `r ≤ n` passes over the first `r - 1` candidates. -/
theorem le_thresholdRule (hrn : r ≤ n) (ω : Ω) :
    ((r - 1 : ℕ) : WithTop ℕ) ≤ thresholdRule n r R ω := by
  rw [thresholdRule_apply, Nat.cast_le]
  exact Function.start_le_hittingBtwn (by omega)

/-- A threshold rule is a stopping time of the rank filtration. -/
theorem isStoppingTime_thresholdRule (hR : ∀ i, Measurable (R i)) :
    IsStoppingTime (rankFiltration R hR) (thresholdRule n r R) :=
  Adapted.isStoppingTime_hittingBtwn (fun _ ↦ measurable_rankFiltration hR le_rfl)
    (measurableSet_singleton 0)

/-- The threshold rule stops at a relatively best candidate `i ∈ [r - 1, n - 1]` exactly when
no candidate in `[r - 1, i)` is relatively best. -/
private theorem setOf_thresholdRule_eq_and_eq_zero {i : ℕ} (hri : r - 1 ≤ i) (hin : i < n) :
    {ω | thresholdRule n r R ω = i ∧ R i ω = 0} =
      ⋂ j ∈ Finset.Icc (r - 1) i, R j ⁻¹' (if j < i then {0}ᶜ else {0}) := by
  ext ω
  simp only [thresholdRule_apply, Nat.cast_inj, Set.mem_ofPred_eq, Set.mem_iInter,
    Finset.mem_Icc, Set.mem_preimage]
  constructor
  · rintro ⟨hτ, hRi⟩ j ⟨hrj, hji⟩
    rcases hji.lt_or_eq with hji | rfl
    · rw [ite_eq_left hji]
      exact (hittingBtwn_eq_iff_of_mem hri (by omega) hRi).1 hτ j hrj hji
    · simpa using hRi
  · intro h
    have hRi : R i ω = 0 := by simpa using h i ⟨hri, le_rfl⟩
    refine ⟨(hittingBtwn_eq_iff_of_mem hri (by omega) hRi).2 fun j hrj hji ↦ ?_, hRi⟩
    simpa [hji] using h j ⟨hrj, hji.le⟩

/-- The probability that the threshold rule stops at the relatively best candidate
`i ∈ [r - 1, n - 1]` is `(∏_{j = r - 1}^{i - 1} j / (j + 1)) / (i + 1)`. -/
private theorem measureReal_thresholdRule_eq_and_eq_zero (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) {i : ℕ} (hri : r - 1 ≤ i) (hin : i < n) :
    μ.real {ω | thresholdRule n r R ω = i ∧ R i ω = 0} =
      (∏ j ∈ Finset.Ico (r - 1) i, (j : ℝ) / (j + 1)) * ((i : ℝ) + 1)⁻¹ := by
  rw [setOf_thresholdRule_eq_and_eq_zero hri hin, measureReal_def,
    h.measure_inter_preimage_eq_mul fun j hj ↦ (Finset.mem_Icc.1 hj).2.trans_lt hin,
    ENNReal.toReal_prod, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_succ_top hri,
    ite_eq_right (lt_irrefl i)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji := (Finset.mem_Ico.1 hj).2
    rw [ite_eq_left hji]
    simp only [← measureReal_def, Set.preimage, Set.mem_compl_singleton_iff]
    exact h.measureReal_rank_ne_zero hR (hji.trans hin)
  · simp only [← measureReal_def, Set.preimage, Set.mem_singleton_iff]
    exact h.measureReal_rank_eq hin (Nat.zero_le i)

/-- The threshold rule with threshold `1` wins with probability `1 / n`. -/
@[simp]
theorem thresholdWinProb_one : thresholdWinProb n 1 = 1 / n :=
  ite_eq_left rfl

/-- The winning probability of a threshold rule with threshold `r ≠ 1`. -/
theorem thresholdWinProb_of_ne_one (hr : r ≠ 1) :
    thresholdWinProb n r = ((r : ℝ) - 1) / n * ∑ k ∈ Finset.Icc r n, 1 / ((k : ℝ) - 1) :=
  ite_eq_right hr

/-- For `r ≥ 2`, `TauCeti.thresholdWinProb n r` is `(r - 1) / n * ∑_{k = r - 1}^{n - 1} 1 / k`. -/
theorem thresholdWinProb_eq_sum_Ico (hr : 2 ≤ r) :
    thresholdWinProb n r = ((r : ℝ) - 1) / n * ∑ k ∈ Finset.Ico (r - 1) n, (k : ℝ)⁻¹ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
  rw [thresholdWinProb_of_ne_one (by omega), ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_add', Nat.add_sub_cancel]
  push_cast
  simp

/-- **The increments of the winning probability.** For `1 ≤ r ≤ n`,
`thresholdWinProb n (r + 1) - thresholdWinProb n r = (∑_{k = r + 1}^{n} 1 / (k - 1) - 1) / n`.
For `r < n` this is the change in the winning probability when the threshold is raised from `r` to
`r + 1`; at `r = n`, `thresholdWinProb n (n + 1) = 0` is not a winning probability. -/
theorem thresholdWinProb_add_one_sub (hr : 1 ≤ r) (hrn : r ≤ n) :
    thresholdWinProb n (r + 1) - thresholdWinProb n r =
      (∑ k ∈ Finset.Icc (r + 1) n, 1 / ((k : ℝ) - 1) - 1) / n := by
  rw [thresholdWinProb_of_ne_one (by omega)]
  push_cast
  rcases hr.eq_or_lt with rfl | hr
  · rw [thresholdWinProb_one]
    ring
  have hr1 : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hr.ne')
  rw [thresholdWinProb_of_ne_one hr.ne', ← Finset.add_sum_Ioc_eq_sum_Icc hrn,
    ← Finset.Icc_add_one_left_eq_Ioc]
  field_simp
  ring

/-- The expected adapted reward of the threshold rule with threshold `r ≤ n` is
`1 / n * ∑_{i = r - 1}^{n - 1} ∏_{j = r - 1}^{i - 1} j / (j + 1)`: the rule stops at the
relatively best candidate `i ∈ [r - 1, n - 1]` with probability
`(∏_{j = r - 1}^{i - 1} j / (j + 1)) / (i + 1)`, and the adapted reward there is `(i + 1) / n`. -/
private theorem integral_stoppedValue_secretaryAdaptedReward_thresholdRule
    (hR : ∀ i, Measurable (R i)) (h : IsRelativeRanks μ n R) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ ω, stoppedValue (secretaryAdaptedReward n R) (thresholdRule n r R) ω ∂μ =
      1 / n * ∑ i ∈ Finset.Ico (r - 1) n, ∏ j ∈ Finset.Ico (r - 1) i, (j : ℝ) / (j + 1) := by
  have := h.isProbabilityMeasure
  -- The rule stops at a time in `[r - 1, n - 1]`, and the adapted reward at `i` is `(i + 1) / n`
  -- on the event that candidate `i` is relatively best.
  have hsv : stoppedValue (secretaryAdaptedReward n R) (thresholdRule n r R) =
      ∑ i ∈ Finset.Ico (r - 1) n,
        {ω | thresholdRule n r R ω = i ∧ R i ω = 0}.indicator fun _ ↦ ((i : ℝ) + 1) / n := by
    rw [stoppedValue_eq_of_mem_finset fun ω ↦ ⟨Function.hittingBtwn (R · ω) {0} (r - 1) (n - 1),
      Finset.mem_Ico.2 ⟨Function.start_le_hittingBtwn (by omega),
        (Function.hittingBtwn_le _ _ _ _).trans_lt (show n - 1 < n by omega)⟩,
      (thresholdRule_apply ω).symm⟩]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    ext ω
    simp [Set.indicator_apply, secretaryAdaptedReward_def, (Finset.mem_Ico.1 hi).2, ite_and]
  have hmeas : ∀ i ∈ Finset.Ico (r - 1) n,
      MeasurableSet {ω | thresholdRule n r R ω = i ∧ R i ω = 0} := fun i hi ↦ by
    rw [setOf_thresholdRule_eq_and_eq_zero (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2]
    exact Finset.measurableSet_biInter _ fun j _ ↦ hR j MeasurableSet.of_discrete
  rw [hsv]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun i hi ↦ (integrable_const _).indicator (hmeas i hi), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hri, hin⟩ := Finset.mem_Ico.1 hi
  rw [integral_indicator_const _ (hmeas i hi), smul_eq_mul,
    measureReal_thresholdRule_eq_and_eq_zero hR h hri hin]
  field_simp

/-- **The winning probability of a threshold rule.** For relative ranks of `n` candidates in
uniformly random order and a threshold `1 ≤ r ≤ n`, the threshold rule with threshold `r` selects
the best candidate with probability `TauCeti.thresholdWinProb n r`.

See Ferguson, *Optimal Stopping and Applications*, §2.1, equation (3). -/
theorem integral_stoppedValue_thresholdRule (hR : ∀ i, Measurable (R i))
    (h : IsRelativeRanks μ n R) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ ω, stoppedValue (secretaryReward n R) (thresholdRule n r R) ω ∂μ = thresholdWinProb n r := by
  rw [integral_stoppedValue_secretaryReward hR h (isStoppingTime_thresholdRule hR)
    thresholdRule_le, integral_stoppedValue_secretaryAdaptedReward_thresholdRule hR h hr hrn]
  rcases hr.eq_or_lt with rfl | hr
  · -- With threshold `1`, the rule stops at candidate `0`, who is always relatively best.
    rw [thresholdWinProb_one, Finset.sum_eq_single_of_mem 0 (Finset.mem_Ico.2 (by omega))
      fun i _ hi ↦ Finset.prod_eq_zero (i := 0) (Finset.mem_Ico.2 (by omega)) (by simp)]
    simp
  · -- With threshold `r ≥ 2`, the product telescopes to `(r - 1) / i`.
    have htele : ∀ i ∈ Finset.Ico (r - 1) n,
        ∏ j ∈ Finset.Ico (r - 1) i, (j : ℝ) / (j + 1) = ((r - 1 : ℕ) : ℝ) / i := fun i hi ↦
      Finset.prod_Ico_div_add_one (Finset.mem_Ico.1 hi).1 (by grind)
    rw [thresholdWinProb_eq_sum_Ico hr, Finset.sum_congr rfl htele, Nat.cast_sub hr.le,
      Nat.cast_one]
    simp only [div_eq_mul_inv, ← Finset.mul_sum]
    ring

end TauCeti
