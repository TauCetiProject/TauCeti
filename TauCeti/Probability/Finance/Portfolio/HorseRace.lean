/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.Portfolio.LogOptimal

/-!
# The horse race

In a horse race on the finite set `ι` of horses, the outcome is the winning horse `ω ∈ ι`, and
one unit bet on horse `j` pays the odds `o j` if `j` wins and nothing otherwise. As a market of
one period on `Ω = ι` this is the random vector `horseRace o ω = Pi.single ω (o ω)` of price
relatives, and betting the fraction `b j` of wealth on horse `j` is the portfolio `b`, with return
`b ω * o ω` when `ω` wins.

The expected score of horse `j` at the bet `b` is `P {j} / b j`, read in `ℝ≥0∞`, so by the
Kuhn-Tucker conditions `TauCeti.Finance.isLogOptimal_iff_score_le_one` the log-optimal bet is the
vector of win probabilities, whatever the (positive) odds: Kelly's rule of proportional betting.
In particular a horse that cannot win gets nothing.

## Main definitions

* `TauCeti.Finance.horseRace o`: the price relatives of the horse race with odds `o`.

## Main statements

* `TauCeti.Finance.score_horseRace`: the score of horse `j` is `P {j} / ofReal (b j)`.
* `TauCeti.Finance.isLogOptimal_horseRace_iff`: for positive odds, `b` is log-optimal if and only
  if `b j = P.real {j}` for every horse `j`.

## References

* J. L. Kelly, Jr., *A new interpretation of information rate*, Bell System Technical Journal 35
  (1956), 917-926, doi:10.1002/j.1538-7305.1956.tb03809.x.
* Leo Breiman, *Optimal gambling systems for favorable games*, Proceedings of the Fourth Berkeley
  Symposium on Mathematical Statistics and Probability, vol. 1 (1961), 65-78.
  Proposition 2, p. 68.
* Paul H. Algoet and Thomas M. Cover, *Asymptotic optimality and asymptotic equipartition
  properties of log-optimum investment*, Annals of Probability 16 (1988), no. 2, 876-898,
  doi:10.1214/aop/1176991793. Section 8, p. 895.
-/

public section

noncomputable section

open MeasureTheory Finset Matrix
open scoped ENNReal

namespace TauCeti.Finance

variable {ι : Type*} [DecidableEq ι]

/-- The price relatives of the horse race with odds `o`: when horse `ω` wins, asset `ω` pays
`o ω` per unit and every other asset pays nothing. -/
def horseRace (o : ι → ℝ) (ω : ι) : ι → ℝ :=
  Pi.single ω (o ω)

/-- When horse `ω` wins, the price relatives of the horse race are `Pi.single ω (o ω)`. -/
theorem horseRace_def (o : ι → ℝ) (ω : ι) : horseRace o ω = Pi.single ω (o ω) := (rfl)

/-- When horse `ω` wins, asset `ω` pays the odds `o ω`. -/
@[simp]
theorem horseRace_self (o : ι → ℝ) (ω : ι) : horseRace o ω ω = o ω := by
  simp [horseRace_def]

/-- When horse `ω` wins, every other asset pays nothing. -/
@[simp]
theorem horseRace_of_ne (o : ι → ℝ) {ω j : ι} (h : j ≠ ω) : horseRace o ω j = 0 := by
  simp [horseRace_def, h]

/-- For nonnegative odds the price relatives of the horse race are nonnegative. -/
theorem horseRace_nonneg {o : ι → ℝ} (ho : ∀ j, 0 ≤ o j) (ω j : ι) : 0 ≤ horseRace o ω j := by
  obtain rfl | h := eq_or_ne j ω
  · simpa using ho j
  · simp [h]

variable [Fintype ι]

/-- When horse `ω` wins, the bet `b` returns `b ω * o ω`. -/
@[simp]
theorem dotProduct_horseRace (o b : ι → ℝ) (ω : ι) : b ⬝ᵥ horseRace o ω = b ω * o ω := by
  simp [horseRace_def]

/-- When horse `ω` wins, the price relatives of the horse race sum to `o ω`. -/
@[simp]
theorem sum_horseRace (o : ι → ℝ) (ω : ι) : ∑ j, horseRace o ω j = o ω := by
  simp [horseRace_def]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The expected score of horse `j` with positive odds at the bet `b` is `P {j} / b j`, read in
`ℝ≥0∞`: it is infinite when `b j ≤ 0` and `j` wins with positive probability. -/
theorem score_horseRace (P : Measure ι) {o : ι → ℝ} (b : ι → ℝ) {j : ι} (hj : 0 < o j) :
    score P (horseRace o) b j = P {j} / ENNReal.ofReal (b j) := by
  have hdiv : ENNReal.ofReal (o j) / ENNReal.ofReal (b j * o j) = 1 / ENNReal.ofReal (b j) := by
    rw [ENNReal.ofReal_mul' hj.le, ← ENNReal.mul_div_mul_right 1 _ (ENNReal.ofReal_pos.2 hj).ne'
      ENNReal.ofReal_ne_top, one_mul]
  rw [score_def, lintegral_fintype,
    sum_eq_single_of_mem j (mem_univ j) fun ω _ hω ↦ by simp [Ne.symm hω],
    horseRace_self, dotProduct_horseRace, hdiv, one_div, ← ENNReal.div_eq_inv_mul]

/-- **The log-optimal bet in a horse race.** For positive odds `o` and every probability measure
`P` on the horses, the bet `b` is log-optimal if and only if `b j = P.real {j}` for every horse
`j`: bet the win probabilities, whatever the odds. -/
theorem isLogOptimal_horseRace_iff (P : Measure ι) [IsProbabilityMeasure P] {o : ι → ℝ}
    (ho : ∀ j, 0 < o j) {b : ι → ℝ} :
    IsLogOptimal P (horseRace o) b ↔ ∀ j, b j = P.real {j} := by
  rw [(isLogOptimal_iff_score_le_one (measurable_of_countable _).aemeasurable
    (ae_of_all _ fun ω j ↦ horseRace_nonneg (fun j ↦ (ho j).le) ω j)
    (ae_of_all _ fun ω ↦ by simpa using ho ω)).1]
  simp only [score_horseRace P b (ho _), mem_simplex_iff]
  constructor
  · rintro ⟨⟨hb0, hb1⟩, hle⟩
    have hle' (j : ι) : P.real {j} ≤ b j := by
      have := (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top)
        (Or.inr one_ne_zero)).1 (hle j)
      rw [one_mul, ← ofReal_measureReal] at this
      exact (ENNReal.ofReal_le_ofReal_iff (hb0 j)).1 this
    have hsum : ∑ j, P.real {j} = ∑ j, b j := by
      rw [hb1, sum_measureReal_singleton, coe_univ, probReal_univ]
    exact fun j ↦ ((sum_eq_sum_iff_of_le fun j _ ↦ hle' j).1 hsum j (mem_univ j)).symm
  · intro hb
    refine ⟨⟨fun j ↦ hb j ▸ measureReal_nonneg, ?_⟩, fun j ↦ ?_⟩
    · simp_rw [hb, sum_measureReal_singleton, coe_univ, probReal_univ]
    · rw [hb, ofReal_measureReal]
      exact ENNReal.div_self_le_one

end TauCeti.Finance
