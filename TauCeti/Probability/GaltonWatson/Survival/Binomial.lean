/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Thinning

/-!
# Extinction and survival of a Galton–Watson process with binomial offspring

Let `q = Bin(n, p).extinctionProb` be the extinction probability of a Galton–Watson process whose
offspring law is `Bin(n, p)`. Its generating function is `s ↦ (1 - p + p s) ^ n`, so `q` is the
least root of `q = (1 - p + p q) ^ n` in `[0, 1]`, and the general criterion for extinction says
that `q < 1` exactly when `n p > 1`, or `n = 1` and `p = 1`.

In terms of the survival probability `ζ = 1 - q` the equation reads `1 - ζ = (1 - p ζ) ^ n`: an
individual has no surviving line of descent when none of `n` potential children both is born and
has one. We show that, unless `n = p = 1`, this equation has a root in `(0, 1]` exactly when
`n p > 1`, and that the root is then unique and equal to `1 - q`. For `n = 2` and `n = 3` it can be
solved by hand:

* `ζ = (2 p - 1) / p ^ 2`, that is `q = ((1 - p) / p) ^ 2`, for `n = 2` and `p ≥ 1 / 2`;
* `ζ = (3 - √(4 / p - 3)) / (2 p)` for `n = 3` and `p ≥ 1 / 3`.

The open cluster of the root in Bernoulli(`p`) bond percolation on the `n`-ary tree grows like this
process, so `ζ` is the probability that this cluster is infinite.

The general part of this file is adapted from its counterpart for Poisson offspring,
`TauCeti.Probability.GaltonWatson.PoissonExtinction`: the criteria for extinction, the fixed-point
equation, and above all `TauCeti.Probability.mem_Ioc_and_one_sub_eq_pow_iff`, whose statement is
modelled on `TauCeti.Probability.pos_and_one_sub_eq_exp_neg_mul_iff`. Both are cases of
`MeasureTheory.Measure.mem_Ioc_and_pgf_one_sub_eq_iff`, which holds for every offspring law.

## Main results

* `TauCeti.Probability.extinctionProb_binomial_eq_one_iff`,
  `TauCeti.Probability.extinctionProb_binomial_lt_one_iff`: when extinction is certain, and when it
  is not.
* `TauCeti.Probability.one_sub_add_mul_extinctionProb_binomial_pow`: `(1 - p + p q) ^ n = q`.
* `TauCeti.Probability.mem_Ioc_and_one_sub_eq_pow_iff`: unless `n = p = 1`, a real `ζ ∈ (0, 1]`
  solves `1 - ζ = (1 - p ζ) ^ n` if and only if `n p > 1` and `ζ = 1 - q`.
* `TauCeti.Probability.extinctionProb_binomial_two`,
  `TauCeti.Probability.extinctionProb_binomial_three`: the values for `n = 2` and `n = 3`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Proposition 5.4 and §5.2.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real unitInterval

namespace TauCeti.Probability

variable {n : ℕ} {p : I}

/-- The mean `n p` of the offspring law `Bin(n, p)`, as the image of a real number. -/
private theorem offspringMean_binomial_eq_ofReal :
    (binomial n p).offspringMean = ENNReal.ofReal (n * p) := by
  rw [offspringMean_binomial, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]

/-- The offspring law `Bin(n, p)` is the point mass at `1` if and only if `n = 1` and `p = 1`. -/
private theorem binomial_singleton_one_eq_one_iff : binomial n p {1} = 1 ↔ n = 1 ∧ p = 1 := by
  simp [binomial_singleton_eq_one_iff, eq_comm (a := 1)]

/-- A Galton–Watson process with offspring law `Bin(n, p)` dies out almost surely if and only if
`n p ≤ 1` and it is not the case that `n = 1` and `p = 1`. -/
theorem extinctionProb_binomial_eq_one_iff :
    (binomial n p).extinctionProb = 1 ↔ (n : ℝ) * p ≤ 1 ∧ ¬(n = 1 ∧ p = 1) := by
  rw [extinctionProb_eq_one_iff, offspringMean_binomial_eq_ofReal, ENNReal.ofReal_le_one, ne_eq,
    binomial_singleton_one_eq_one_iff]

/-- A Galton–Watson process with offspring law `Bin(n, p)` survives with positive probability if
and only if `n p > 1`, or `n = 1` and `p = 1`. -/
theorem extinctionProb_binomial_lt_one_iff :
    (binomial n p).extinctionProb < 1 ↔ 1 < (n : ℝ) * p ∨ (n = 1 ∧ p = 1) := by
  rw [extinctionProb_lt_one_iff, offspringMean_binomial_eq_ofReal, ENNReal.one_lt_ofReal,
    binomial_singleton_one_eq_one_iff]

variable (n p) in
/-- The extinction probability `q` of the offspring law `Bin(n, p)` solves
`(1 - p + p q) ^ n = q`. -/
@[simp]
theorem one_sub_add_mul_extinctionProb_binomial_pow :
    (1 - (p : ℝ) + p * (binomial n p).extinctionProb) ^ n = (binomial n p).extinctionProb := by
  rw [← pgf_binomial]
  exact pgf_extinctionProb

/-- **The survival probability of binomial offspring.** Unless `n = 1` and `p = 1`, a real
`ζ ∈ (0, 1]` solves `1 - ζ = (1 - p ζ) ^ n` if and only if `n p > 1` and `ζ` is the survival
probability `1 - q` of the Galton–Watson process with offspring law `Bin(n, p)`. The root `ζ = 0`,
which exists for all `n` and `p`, is excluded, and so are roots above `1`, such as `3 + √5` for
`n = 3` and `p = 1 / 2`.
For `n = 1` and `p = 1` every `ζ` is a root. -/
theorem mem_Ioc_and_one_sub_eq_pow_iff (h : ¬(n = 1 ∧ p = 1)) {ζ : ℝ} :
    ζ ∈ Set.Ioc 0 1 ∧ 1 - ζ = (1 - p * ζ) ^ n ↔
      1 < (n : ℝ) * p ∧ ζ = 1 - (binomial n p).extinctionProb := by
  have key := mem_Ioc_and_pgf_one_sub_eq_iff (mt binomial_singleton_one_eq_one_iff.1 h) (ζ := ζ)
  rwa [offspringMean_binomial_eq_ofReal, ENNReal.one_lt_ofReal, pgf_binomial,
    show 1 - (p : ℝ) + p * (1 - ζ) = 1 - p * ζ by ring, eq_comm (b := 1 - ζ)] at key

/-- For `p ≥ 1 / 2`, the extinction probability of the offspring law `Bin(2, p)` is
`((1 - p) / p) ^ 2`. For `p ≤ 1 / 2` it is `1`, by `extinctionProb_binomial_eq_one_iff`. -/
theorem extinctionProb_binomial_two (hp : 1 / 2 ≤ (p : ℝ)) :
    (binomial 2 p).extinctionProb = ((1 - p) / p) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by linarith
  rcases hp.eq_or_lt with hp | hp
  · rw [extinctionProb_binomial_eq_one_iff.2 ⟨by rw [← hp]; norm_num, by simp⟩, ← hp]
    norm_num
  · refine (eq_extinctionProb_of_pgf_eq_self (by simp) (sq_nonneg _) ?_ ?_).symm
    · rw [sq_lt_one_iff₀ (div_nonneg (one_sub_nonneg p) hp0.le), div_lt_one hp0]
      linarith
    · rw [pgf_binomial]
      field_simp
      ring

/-- For `p ≥ 1 / 3`, the extinction probability of the offspring law `Bin(3, p)` is
`1 - (3 - √(4 / p - 3)) / (2 p)`. For `p ≤ 1 / 3` it is `1`, by
`extinctionProb_binomial_eq_one_iff`. -/
theorem extinctionProb_binomial_three (hp : 1 / 3 ≤ (p : ℝ)) :
    (binomial 3 p).extinctionProb = 1 - (3 - √(4 / p - 3)) / (2 * p) := by
  have hp0 : (0 : ℝ) < p := by linarith
  rcases hp.eq_or_lt with hp | hp
  · rw [extinctionProb_binomial_eq_one_iff.2 ⟨by rw [← hp]; norm_num, by simp⟩, ← hp,
      show (4 / (1 / 3) - 3 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    norm_num
  · have hr1 : 1 ≤ 4 / (p : ℝ) - 3 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hp0]
      linarith [le_one p]
    have hr3 : 4 / (p : ℝ) - 3 < 3 ^ 2 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp0]
      linarith
    have hpr : (p : ℝ) * (√(4 / p - 3) ^ 2 + 3) = 4 := by
      rw [sq_sqrt (zero_le_one.trans hr1)]
      field_simp
      ring
    replace hr1 := one_le_sqrt.2 hr1
    replace hr3 := (sqrt_lt' (by norm_num)).2 hr3
    generalize √(4 / (p : ℝ) - 3) = r at *
    -- By `hpr`, the root `ζ` and `p ζ` are polynomials in `r`.
    have hζ : (3 - r) / (2 * p) = (3 - r) * (r ^ 2 + 3) / 8 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      linear_combination (-2 * (3 - r)) * hpr
    have hpζ : p * ((3 - r) / (2 * p)) = (3 - r) / 2 := by field_simp
    -- Both `ζ ≤ 1` and the equation for `ζ` come from `1 - ζ = ((r - 1) / 2) ^ 3`.
    have hζr : 1 - (3 - r) / (2 * p) = ((r - 1) / 2) ^ 3 := by rw [hζ]; ring
    have hζ0 : 0 < (3 - r) / (2 * p) := div_pos (sub_pos.2 hr3) (by positivity)
    have hζ1 : (3 - r) / (2 * p) ≤ 1 :=
      sub_nonneg.1 (hζr ▸ pow_nonneg (div_nonneg (sub_nonneg.2 hr1) zero_le_two) 3)
    have hmem := (mem_Ioc_and_one_sub_eq_pow_iff (n := 3) (p := p) (by simp)).1
      ⟨⟨hζ0, hζ1⟩, by rw [hζr, hpζ]; ring⟩
    linarith [hmem.2]

end TauCeti.Probability
