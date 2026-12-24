/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Extinction and survival of a Galton–Watson process with Poisson offspring

Let `q = (poissonMeasure c).extinctionProb` be the extinction probability of a Galton–Watson
process whose offspring law is Poisson of mean `c ≥ 0`. Its generating function is
`s ↦ exp (c (s - 1))`, so `q` is the least root of `q = exp (c (q - 1))` in `[0, 1]`, and the
general criterion for extinction says that `q = 1` exactly when `c ≤ 1`.

For `c > 1` the survival probability `ζ = 1 - q` is the size, as a fraction of `n`, of the giant
cluster of the binomial random graph `G(n, c / n)`, and it is usually introduced as the positive
root of `1 - ζ = exp (-c ζ)`. We show that this equation has a positive root exactly when
`c > 1`, and that the root is then unique and equal to `1 - q`.

Conditioned to die out, the process is Galton–Watson with Poisson offspring of mean `c q`
(`MeasureTheory.Measure.IsGaltonWatson.cond_extinct_poissonMeasure`). This dual mean is
subcritical, `c q < 1`, unless `c = 1`, and `c` and `c q` have the same Cramér rate
`λ - 1 - log λ` (the rate of the Poisson law of mean `λ` at `1`), since
`c q e^(-c q) = c e^(-c)`.

## Main results

* `MeasureTheory.Measure.offspringMean_poissonMeasure`: the mean of `Po(c)` is `c`.
* `MeasureTheory.Measure.exp_mul_extinctionProb_poissonMeasure_sub_one`: `exp (c (q - 1)) = q`.
* `MeasureTheory.Measure.extinctionProb_poissonMeasure_eq_one_iff`,
  `MeasureTheory.Measure.extinctionProb_poissonMeasure_lt_one_iff`: `q = 1` if and only if
  `c ≤ 1`, and `q < 1` if and only if `1 < c`.
* `MeasureTheory.Measure.pos_and_one_sub_eq_exp_neg_mul_iff`: `ζ > 0` solves
  `1 - ζ = exp (-c ζ)` if and only if `1 < c` and `ζ = 1 - q`;
  `MeasureTheory.Measure.existsUnique_pos_one_sub_eq_exp_neg_mul`: for `c > 1` the equation has a
  unique positive root.
* `MeasureTheory.Measure.mul_extinctionProb_poissonMeasure_lt_one_iff`: `c q < 1` if and only if
  `c ≠ 1`.
* `MeasureTheory.Measure.mul_extinctionProb_poissonMeasure_sub_one_sub_log`: the rates agree,
  `c q - 1 - log (c q) = c - 1 - log c`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Chapter 3 (Poisson branching processes, and the duality principle, Theorem 3.7) and
  Theorem 4.8 (the giant component).
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorems 2.1.8 and
  2.3.2.
-/

public section

noncomputable section

open ProbabilityTheory TauCeti.Probability Real
open scoped NNReal

namespace MeasureTheory.Measure

variable (c : ℝ≥0)

/-- The mean of the Poisson law of mean `c`, as an offspring law, is `c`. -/
@[simp]
theorem offspringMean_poissonMeasure : (poissonMeasure c).offspringMean = c := by
  rw [offspringMean_def, lintegral_natCast_poissonMeasure]

/-- A Poisson law is never the point mass at `1`: it charges `0`. -/
private theorem poissonMeasure_singleton_one_ne_one : poissonMeasure c {1} ≠ 1 := by
  intro h
  have h0 : poissonMeasure c {0} = 0 :=
    measure_mono_null (by simp) ((prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 h)
  exact (poissonMeasure_singleton_ne_zero_iff c 0).2 (Or.inr rfl) h0

/-- The extinction probability `q` of Poisson offspring of mean `c` solves
`exp (c (q - 1)) = q`. -/
theorem exp_mul_extinctionProb_poissonMeasure_sub_one :
    exp (c * ((poissonMeasure c).extinctionProb - 1)) = (poissonMeasure c).extinctionProb := by
  rw [← pgf_poissonMeasure]
  exact pgf_extinctionProb

/-- The extinction probability of Poisson offspring is positive. -/
theorem extinctionProb_poissonMeasure_pos : 0 < (poissonMeasure c).extinctionProb :=
  exp_mul_extinctionProb_poissonMeasure_sub_one c ▸ exp_pos _

/-- A Galton–Watson process with Poisson offspring of mean `c` dies out almost surely if and only
if `c ≤ 1`. -/
theorem extinctionProb_poissonMeasure_eq_one_iff :
    (poissonMeasure c).extinctionProb = 1 ↔ c ≤ 1 := by
  rw [extinctionProb_eq_one_iff, offspringMean_poissonMeasure, ENNReal.coe_le_one_iff]
  exact and_iff_left (poissonMeasure_singleton_one_ne_one c)

/-- A Galton–Watson process with Poisson offspring of mean `c` survives with positive probability
if and only if `1 < c`. -/
theorem extinctionProb_poissonMeasure_lt_one_iff :
    (poissonMeasure c).extinctionProb < 1 ↔ 1 < c :=
  extinctionProb_le_one.lt_iff_ne.trans <|
    (not_congr (extinctionProb_poissonMeasure_eq_one_iff c)).trans not_le

/-- **The survival probability of Poisson offspring.** A real `ζ > 0` solves
`1 - ζ = exp (-c ζ)` if and only if `c > 1` and `ζ` is the survival probability `1 - q` of the
Galton–Watson process with Poisson offspring of mean `c`. The root `ζ = 0`, which exists for
every `c`, is excluded. -/
theorem pos_and_one_sub_eq_exp_neg_mul_iff {ζ : ℝ} :
    0 < ζ ∧ 1 - ζ = exp (-(c * ζ)) ↔ 1 < c ∧ ζ = 1 - (poissonMeasure c).extinctionProb := by
  have hfix := exp_mul_extinctionProb_poissonMeasure_sub_one c
  constructor
  · rintro ⟨hζ0, hζ⟩
    -- `1 - ζ` is a fixed point of the generating function in `[0, 1)`, hence equal to `q`
    have hs1 : 1 - ζ < 1 := by linarith
    have hpgf : pgf id (poissonMeasure c) (1 - ζ) = 1 - ζ := by
      rw [pgf_poissonMeasure, sub_sub_cancel_left, mul_neg, hζ]
    have hq := eq_extinctionProb_of_pgf_eq_self (poissonMeasure_singleton_one_ne_one c)
      (hζ ▸ (exp_pos _).le) hs1 hpgf
    exact ⟨(extinctionProb_poissonMeasure_lt_one_iff c).1 (hq ▸ hs1), by linarith⟩
  · rintro ⟨hc, rfl⟩
    refine ⟨sub_pos.2 ((extinctionProb_poissonMeasure_lt_one_iff c).2 hc), ?_⟩
    rw [sub_sub_cancel, ← mul_neg, neg_sub, hfix]

/-- For `c > 1`, the equation `1 - ζ = exp (-c ζ)` has exactly one positive root, the survival
probability `1 - q` of the Galton–Watson process with Poisson offspring of mean `c`. -/
theorem existsUnique_pos_one_sub_eq_exp_neg_mul {c : ℝ≥0} (hc : 1 < c) :
    ∃! ζ : ℝ, 0 < ζ ∧ 1 - ζ = exp (-(c * ζ)) :=
  ⟨1 - (poissonMeasure c).extinctionProb, (pos_and_one_sub_eq_exp_neg_mul_iff c).2 ⟨hc, rfl⟩,
    fun _ hζ => ((pos_and_one_sub_eq_exp_neg_mul_iff c).1 hζ).2⟩

/-- **The dual mean is subcritical.** For Poisson offspring of mean `c` with extinction
probability `q`, the mean `c q` of the offspring law conditioned on extinction is below `1`
unless `c = 1`. -/
theorem mul_extinctionProb_poissonMeasure_lt_one_iff :
    c * (poissonMeasure c).extinctionProb < 1 ↔ c ≠ 1 := by
  refine ⟨fun h hc => ?_, fun hc => ?_⟩
  · subst hc
    simp [(extinctionProb_poissonMeasure_eq_one_iff 1).2 le_rfl] at h
  rcases hc.lt_or_gt with hc | hc
  · rw [(extinctionProb_poissonMeasure_eq_one_iff c).2 hc.le, mul_one]
    exact_mod_cast hc
  have hq1 := (extinctionProb_poissonMeasure_lt_one_iff c).2 hc
  have hfix := exp_mul_extinctionProb_poissonMeasure_sub_one c
  have hc0 : (0 : ℝ) < c := by exact_mod_cast zero_lt_one.trans hc
  generalize (poissonMeasure c).extinctionProb = q at hq1 hfix ⊢
  -- With `u = c (1 - q) > 0`, `q e^u = 1` gives `c q (e^u - 1) = c - c q = u < e^u - 1`.
  have hu : 0 < c * (1 - q) := mul_pos hc0 (by linarith)
  have hqu : q * exp (c * (1 - q)) = 1 :=
    calc q * exp (c * (1 - q)) = exp (c * (q - 1)) * exp (c * (1 - q)) := by rw [hfix]
      _ = 1 := by rw [← exp_add, show c * (q - 1) + c * (1 - q) = 0 by ring, exp_zero]
  have hexp := add_one_lt_exp hu.ne'
  have hdual : c * q * (exp (c * (1 - q)) - 1) = c * (1 - q) := by
    linear_combination (c : ℝ) * hqu
  by_contra! h
  have := le_mul_of_one_le_left (sub_pos.2 (by linarith : 1 < exp (c * (1 - q)))).le h
  linarith

/-- **Conjugate rates.** For Poisson offspring of mean `c` with extinction probability `q`, the
Cramér rate `λ - 1 - log λ` takes the same value at `λ = c q` as at `λ = c`. -/
theorem mul_extinctionProb_poissonMeasure_sub_one_sub_log :
    c * (poissonMeasure c).extinctionProb - 1 - log (c * (poissonMeasure c).extinctionProb) =
      c - 1 - log c := by
  have hfix := exp_mul_extinctionProb_poissonMeasure_sub_one c
  have hq0 := extinctionProb_poissonMeasure_pos c
  generalize (poissonMeasure c).extinctionProb = q at hfix hq0 ⊢
  rcases eq_or_ne (c : ℝ) 0 with hc | hc
  · simp [hc]
  have hlog : log q = c * (q - 1) := by
    conv_lhs => rw [← hfix]
    exact log_exp _
  rw [log_mul hc hq0.ne', hlog]
  ring

end MeasureTheory.Measure
