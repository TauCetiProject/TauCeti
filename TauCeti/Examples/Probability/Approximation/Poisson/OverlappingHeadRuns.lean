/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.OverlappingHeadRuns
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.Constructions.Pi.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Checks for the Poisson approximation of the number of overlapping head runs

For `n` independent tosses with head probability `p`, the bound of
`TauCeti.Probability.tvDist_headWindowCount_le` on the distance between the law of the number `W` of
head windows of length `w` and the Poisson law with the same mean `λ = (n + 1 - w) p^w` is compared
with the distance itself.

* `w = n`: here `W` is the indicator that all tosses are heads, `λ = p^n`, and the distance is
  `2 p^n (1 - e^(-p^n))`, which is the bound. So the bound is attained for every `n` and `p`.
* `p = 0` and `w ≠ 0`: here `W = 0` and `λ = 0`, and both sides are `0`.
* Three fair tosses and `w = 2`: here `W` is `0`, `1`, `2` with probabilities `5/8`, `1/4`, `1/8`
  and `λ = 1/2`. The distance is `3/2 - (9/4) e^(-1/2) = 0.1353`, and the bound is
  `2 (1 - e^(-1/2)) = 0.7869`.

The tosses `HHHTHH` have three windows of two heads and only two runs of at least two heads.

## Main statements

* `TauCeti.Examples.PoissonOverlappingHeadRuns.tvDist_headWindowCount_self`: the distance for
  `w = n`.
* `TauCeti.Examples.PoissonOverlappingHeadRuns.measureReal_map_headWindowCount_two_singleton`: the
  law of `W` for three fair tosses and `w = 2`.
* `TauCeti.Examples.PoissonOverlappingHeadRuns.tvDist_headWindowCount_two`: its distance from
  `Po(1/2)`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval TauCeti.Probability
open scoped Finset

namespace TauCeti.Examples.PoissonOverlappingHeadRuns

/-- The tosses `HHHTHH` have three windows of two heads, and two runs of at least two heads. -/
example : headWindowCount 2 ![true, true, true, false, true, true] = 3 ∧
    headRunCount 2 ![true, true, true, false, true, true] = 2 := by
  rw [headWindowCount_def, headRunCount_def]
  simp only [isHeadWindow_iff, isHeadRunStart_iff]
  decide

/-! ### Windows of the full length, and tosses that are never heads -/

/-- **Windows of the full length.** For `w = n` the mean number of head windows is `λ = p^n`, and
the law of this number is at distance exactly `2 p^n (1 - e^(-p^n))` from the Poisson law with this
mean. -/
theorem tvDist_headWindowCount_self (n : ℕ) (p : I) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindowCount n))
        (poissonMeasure (unitInterval.toNNReal (p ^ n))) =
      2 * ((p : ℝ) ^ n * (1 - Real.exp (-(p : ℝ) ^ n))) := by
  have hcount : (headWindowCount n : (Fin n → Bool) → ℕ) = Set.indicator {fun _ ↦ true} 1 := by
    funext y
    simp [Set.indicator_apply, funext_iff]
  have hlaw : (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindowCount n) =
      bernoulliMeasure (1 : ℕ) 0 (p ^ n) := by
    rw [hcount, (hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
      (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
    congr 1
    exact Subtype.ext (by simp)
  rw [hlaw, tvDist_bernoulliMeasure_poissonMeasure, Set.Icc.coe_pow]

/-- For `w = n` the bound of `TauCeti.Probability.tvDist_headWindowCount_le`, with `λ = p^n`, is
attained. -/
example (n : ℕ) (p : I) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).map (headWindowCount n))
        (poissonMeasure (unitInterval.toNNReal (p ^ n))) =
      2 * ((1 - Real.exp (-(p : ℝ) ^ n)) / (p : ℝ) ^ n) *
        ((n + 1 - n : ℕ) * (p : ℝ) ^ (2 * n) + 2 * ∑ d ∈ Finset.Ico 1 n,
          (n + 1 - n - d : ℕ) * ((p : ℝ) ^ (2 * n) + (p : ℝ) ^ (n + d))) := by
  have h0 : ∑ d ∈ Finset.Ico 1 n,
      ((n + 1 - n - d : ℕ) : ℝ) * ((p : ℝ) ^ (2 * n) + (p : ℝ) ^ (n + d)) = 0 :=
    Finset.sum_eq_zero fun d hd ↦ by
      rw [show n + 1 - n - d = 0 by have := Finset.mem_Ico.1 hd; omega, Nat.cast_zero, zero_mul]
  rw [tvDist_headWindowCount_self, h0, Nat.add_sub_cancel_left, two_mul n, pow_add]
  rcases eq_or_ne ((p : ℝ) ^ n) 0 with hp | hp
  · simp [hp]
  · field_simp
    norm_num [mul_comm]

/-- **Tosses that are never heads.** For `p = 0` and `w ≠ 0` there is no head window, `λ = 0`, and
the distance from the Poisson law of mean `0` is `0`, as is the bound of
`TauCeti.Probability.tvDist_headWindowCount_le`. -/
example {n w : ℕ} (hw : w ≠ 0) :
    tvDist ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false 0).map (headWindowCount w))
      (poissonMeasure 0) = 0 :=
  le_antisymm (by simpa using tvDist_headWindowCount_le (n := n) w 0 (lam := 0) (by simp [hw]))
    tvDist_nonneg

/-! ### Three fair tosses -/

variable {p : I}

/-- In three tosses, a window of two heads can start at the first or at the second toss. -/
private theorem headWindowCount_two_eq (y : Fin 3 → Bool) :
    headWindowCount 2 y = (y 0 && y 1).toNat + (y 1 && y 2).toNat := by
  rw [headWindowCount_def]
  simp only [isHeadWindow_iff]
  revert y
  decide

/-- In three fair tosses, the number of windows of two heads is `0`, `1` or `2` with probabilities
`5/8`, `1/4` and `1/8`. -/
theorem measureReal_map_headWindowCount_two_singleton (hp : (p : ℝ) = 1 / 2) (k : ℕ) :
    ((Measure.pi fun _ : Fin 3 ↦ bernoulliMeasure true false p).map (headWindowCount 2)).real {k} =
      if k = 0 then 5 / 8 else if k = 1 then 1 / 4 else if k = 2 then 1 / 8 else 0 := by
  -- each of the eight outcomes has probability `1/8`
  have hy (y : Fin 3 → Bool) :
      (Measure.pi fun _ : Fin 3 ↦ bernoulliMeasure true false p).real {y} = 1 / 8 := by
    have hb (b : Bool) : (bernoulliMeasure true false p).real {b} = 1 / 2 := by
      cases b <;> norm_num [hp]
    rw [← Set.univ_pi_singleton, measureReal_pi_pi, Finset.prod_congr rfl fun j _ ↦ hb (y j)]
    norm_num
  have hcard : ((Measure.pi fun _ : Fin 3 ↦ bernoulliMeasure true false p).map
      (headWindowCount 2)).real {k} =
      #{y : Fin 3 → Bool | headWindowCount 2 y = k} * (1 / 8 : ℝ) := by
    rw [map_measureReal_apply (measurable_of_finite _) .of_discrete, ← nsmul_eq_mul,
      ← Finset.sum_const, ← Finset.sum_congr rfl fun y _ ↦ hy y, sum_measureReal_singleton]
    congr 1
    ext y
    simp
  simp only [hcard, headWindowCount_two_eq]
  split_ifs with h0 h1 h2
  · rw [h0, show #{y : Fin 3 → Bool | (y 0 && y 1).toNat + (y 1 && y 2).toNat = 0} = 5 by decide]
    norm_num
  · rw [h1, show #{y : Fin 3 → Bool | (y 0 && y 1).toNat + (y 1 && y 2).toNat = 1} = 2 by decide]
    norm_num
  · rw [h2, show #{y : Fin 3 → Bool | (y 0 && y 1).toNat + (y 1 && y 2).toNat = 2} = 1 by decide]
    norm_num
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun y _ hy ↦ ?_), Nat.cast_zero,
      zero_mul]
    have h₁ := Bool.toNat_le (y 0 && y 1)
    have h₂ := Bool.toNat_le (y 1 && y 2)
    omega

/-- In three fair tosses, the mean number of windows of two heads is `λ = 1/2`, and the law of this
number is at distance `3/2 - (9/4) e^(-1/2)` from `Po(1/2)`. -/
theorem tvDist_headWindowCount_two (hp : (p : ℝ) = 1 / 2) :
    tvDist ((Measure.pi fun _ : Fin 3 ↦ bernoulliMeasure true false p).map (headWindowCount 2))
      (poissonMeasure (1 / 2)) = 3 / 2 - 9 / 4 * Real.exp (-(1 / 2)) := by
  have hP (k : ℕ) : (poissonMeasure (1 / 2)).real {k} =
      Real.exp (-(1 / 2)) * (1 / 2) ^ k / k.factorial := by
    rw [poissonMeasure_real_singleton]
    norm_num
  have hlo := Real.exp_neg_half_gt_d8
  have hhi := Real.exp_neg_half_lt_d8
  -- the count has the larger mass exactly at `0` and `2`
  rw [tvDist_eq_two_mul_sum_measureReal_sub_of_forall_singleton_le (by simp) (s := {0, 2}) ?_ ?_]
  · simp only [measureReal_map_headWindowCount_two_singleton hp, hP]
    norm_num [Nat.factorial]
    ring
  · intro k hk
    fin_cases hk <;>
    rw [measureReal_map_headWindowCount_two_singleton hp, hP] <;>
    norm_num [Nat.factorial] at hlo hhi ⊢ <;> linarith
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [measureReal_map_headWindowCount_two_singleton hp, ite_eq_right hk.1]
    split_ifs with h1
    · rw [h1, hP]
      norm_num at hlo ⊢
      linarith
    · exact (absurd ‹k = 2› hk.2)
    · exact measureReal_nonneg

/-- In three fair tosses and for `w = 2`, the distance is `0.1353` and the bound of
`TauCeti.Probability.tvDist_headWindowCount_le`, with `λ = 1/2`, is
`2 (1 - e^(-1/2)) = 0.7869`, both to within `10⁻⁴`. -/
example (hp : (p : ℝ) = 1 / 2) :
    |tvDist ((Measure.pi fun _ : Fin 3 ↦ bernoulliMeasure true false p).map (headWindowCount 2))
        (poissonMeasure (1 / 2)) - 0.1353| < 1e-4 ∧
      |2 * ((1 - Real.exp (-(1 / 2))) / (1 / 2)) *
        ((3 + 1 - 2 : ℕ) * (p : ℝ) ^ (2 * 2) + 2 * ∑ d ∈ Finset.Ico 1 2,
          (3 + 1 - 2 - d : ℕ) * ((p : ℝ) ^ (2 * 2) + (p : ℝ) ^ (2 + d))) - 0.7869| < 1e-4 := by
  have hlo := Real.exp_neg_half_gt_d8
  have hhi := Real.exp_neg_half_lt_d8
  rw [tvDist_headWindowCount_two hp, hp, Nat.Ico_succ_singleton, Finset.sum_singleton]
  norm_num [abs_lt] at hlo hhi ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end TauCeti.Examples.PoissonOverlappingHeadRuns
