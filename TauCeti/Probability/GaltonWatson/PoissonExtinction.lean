/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.GaltonWatson.Extinction
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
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
subcritical, `c q < 1`, unless `c = 1`; for `c > 1` this is the Poisson case of the general
`MeasureTheory.Measure.deriv_pgf_extinctionProb_lt_one`, since the generating function has slope
`c q` at `q`. Moreover `c` and `c q` have the same Cramér rate `λ - 1 - log λ` (the rate of the
Poisson law of mean `λ` at `1`), since `c q e^(-c q) = c e^(-c)`.

## Main results

* `TauCeti.Probability.offspringMean_poissonMeasure`: the mean of `Po(c)` is `c`.
* `TauCeti.Probability.offspringSpan_poissonMeasure`: the span of `Po(c)` is `1` for `c ≠ 0`.
* `TauCeti.Probability.exp_mul_extinctionProb_poissonMeasure_sub_one`: `exp (c (q - 1)) = q`.
* `TauCeti.Probability.extinctionProb_poissonMeasure_eq_one_iff`,
  `TauCeti.Probability.extinctionProb_poissonMeasure_lt_one_iff`: `q = 1` if and only if
  `c ≤ 1`, and `q < 1` if and only if `1 < c`.
* `TauCeti.Probability.pos_and_one_sub_eq_exp_neg_mul_iff`: `ζ > 0` solves
  `1 - ζ = exp (-c ζ)` if and only if `1 < c` and `ζ = 1 - q`;
  `TauCeti.Probability.existsUnique_pos_one_sub_eq_exp_neg_mul`: for `c > 1` the equation has a
  unique positive root.
* `TauCeti.Probability.one_sub_exp_neg_mul_lt`: `1 - exp (-c x) < x` for `x > ζ`.
* `TauCeti.Probability.antitone_extinctionProb_poissonMeasure`,
  `TauCeti.Probability.lipschitzWith_extinctionProb_poissonMeasure`: `q` is nonincreasing and
  `2`-Lipschitz in `c`.
* `TauCeti.Probability.extinctionProb_binomial_le_extinctionProb_poissonMeasure`: `Bin(m, p)`
  offspring dies out with at most the probability of Poisson offspring of mean `m p`.
* `TauCeti.Probability.mul_extinctionProb_poissonMeasure_lt_one_iff`: `c q < 1` if and only if
  `c ≠ 1`.
* `TauCeti.Probability.mul_extinctionProb_poissonMeasure_sub_one_sub_log`: the rates agree,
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

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability

variable (c : ℝ≥0)

/-- The mean of the Poisson law of mean `c`, as an offspring law, is `c`. -/
@[simp]
theorem offspringMean_poissonMeasure : (poissonMeasure c).offspringMean = c := by
  rw [offspringMean_def, lintegral_natCast_poissonMeasure]

variable {c} in
/-- The Poisson law of mean `c ≠ 0`, as an offspring law, has span `1`. For `c = 0` it is the point
mass at `0`, of span `0`. -/
@[simp]
theorem offspringSpan_poissonMeasure (hc : c ≠ 0) : (poissonMeasure c).offspringSpan = 1 :=
  Nat.dvd_one.1 <| offspringSpan_dvd <| (poissonMeasure_singleton_ne_zero_iff c 1).2 (.inl hc)

/-- The extinction probability `q` of Poisson offspring of mean `c` solves
`exp (c (q - 1)) = q`. -/
@[simp]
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
  exact and_iff_left (poissonMeasure_singleton_ne_one c one_ne_zero)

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
    have hq := eq_extinctionProb_of_pgf_eq_self (poissonMeasure_singleton_ne_one c one_ne_zero)
      (hζ ▸ (exp_pos _).le) hs1 hpgf
    exact ⟨(extinctionProb_poissonMeasure_lt_one_iff c).1 (hq ▸ hs1), by linarith⟩
  · rintro ⟨hc, rfl⟩
    refine ⟨sub_pos.2 ((extinctionProb_poissonMeasure_lt_one_iff c).2 hc), ?_⟩
    rw [sub_sub_cancel, ← mul_neg, neg_sub, hfix]

/-- For `c > 1`, the equation `1 - ζ = exp (-c ζ)` has exactly one positive root. By
`pos_and_one_sub_eq_exp_neg_mul_iff` it is the survival probability `1 - q` of the Galton–Watson
process with Poisson offspring of mean `c`. -/
theorem existsUnique_pos_one_sub_eq_exp_neg_mul {c : ℝ≥0} (hc : 1 < c) :
    ∃! ζ : ℝ, 0 < ζ ∧ 1 - ζ = exp (-(c * ζ)) :=
  ⟨1 - (poissonMeasure c).extinctionProb, (pos_and_one_sub_eq_exp_neg_mul_iff c).2 ⟨hc, rfl⟩,
    fun _ hζ => ((pos_and_one_sub_eq_exp_neg_mul_iff c).1 hζ).2⟩

/-- Above the positive root `ζ` of `1 - ζ = exp (-c ζ)`, the strictly concave function
`x ↦ 1 - exp (-c x)` lies below the diagonal. -/
theorem one_sub_exp_neg_mul_lt {c ζ x : ℝ} (hζ : 1 - ζ = exp (-(c * ζ))) (hζ0 : 0 < ζ)
    (hx : ζ < x) : 1 - exp (-(c * x)) < x := by
  by_contra! h
  -- Otherwise the function is above the diagonal at `x`, and strictly above it at `ζ < x`.
  have hx0 : 0 < x := hζ0.trans hx
  have hc : c ≠ 0 := by
    rintro rfl
    simp [hζ0.ne'] at hζ
  have h' := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-(c * x)))
    (by simp [hc, hx0.ne']) (sub_pos.2 ((div_lt_one hx0).2 hx)) (div_pos hζ0 hx0)
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h'
  rw [show ζ / x * -(c * x) = -(c * ζ) by field_simp, ← hζ] at h'
  have h₁ : ζ / x * exp (-(c * x)) ≤ ζ / x * (1 - x) := by gcongr; linarith
  rw [show ζ / x * (1 - x) = ζ / x - ζ by field_simp] at h₁
  linarith

/-- The extinction probability of Poisson offspring decreases with the mean. -/
theorem antitone_extinctionProb_poissonMeasure :
    Antitone fun c : ℝ≥0 ↦ (poissonMeasure c).extinctionProb := by
  refine fun c d hcd ↦ extinctionProb_le_of_pgf_le extinctionProb_nonneg ?_
  calc pgf id (poissonMeasure d) (poissonMeasure c).extinctionProb
      ≤ exp (c * ((poissonMeasure c).extinctionProb - 1)) := by
        rw [pgf_poissonMeasure]
        exact exp_le_exp.2 (mul_le_mul_of_nonpos_right (by exact_mod_cast hcd)
          (sub_nonpos.2 extinctionProb_le_one))
    _ = _ := exp_mul_extinctionProb_poissonMeasure_sub_one c

/-- Binomial offspring dies out with at most the probability of Poisson offspring of the same mean,
since `(1 - p + p s)^m ≤ exp (m p (s - 1))` compares the generating functions. -/
theorem extinctionProb_binomial_le_extinctionProb_poissonMeasure (m : ℕ) (p : unitInterval) :
    (binomial m p).extinctionProb ≤
      (poissonMeasure (m * unitInterval.toNNReal p)).extinctionProb := by
  have hfix := exp_mul_extinctionProb_poissonMeasure_sub_one (m * unitInterval.toNNReal p)
  have hq0 := extinctionProb_nonneg (ν := poissonMeasure (m * unitInterval.toNNReal p))
  refine extinctionProb_le_of_pgf_le hq0 ?_
  generalize (poissonMeasure (m * unitInterval.toNNReal p)).extinctionProb = q at hfix hq0 ⊢
  have hp : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.property.2
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  calc pgf id (binomial m p) q = (1 - p + p * q) ^ m := pgf_binomial m p q
    _ ≤ exp (p * (q - 1)) ^ m := by
        gcongr
        linarith [add_one_le_exp (p * (q - 1))]
    _ = q := by
        rw [← exp_natCast_mul, ← mul_assoc]
        simpa using hfix

/-- **The survival probability of Poisson offspring is Lipschitz in the mean**, with constant `2`:
the survival probabilities for the means `c` and `d` differ by at most `2 |c - d|`. -/
theorem lipschitzWith_extinctionProb_poissonMeasure :
    LipschitzWith 2 fun c : ℝ≥0 ↦ (poissonMeasure c).extinctionProb := by
  -- By monotonicity it is enough to bound the decrease of `q` from a mean `c` to a mean `d ≥ c`.
  have key {c d : ℝ≥0} (hcd : c ≤ d) :
      (poissonMeasure c).extinctionProb - (poissonMeasure d).extinctionProb ≤ 2 * (d - c) := by
    have hfix := exp_mul_extinctionProb_poissonMeasure_sub_one d
    have hq := extinctionProb_poissonMeasure_pos d
    generalize (poissonMeasure d).extinctionProb = q at hfix hq ⊢
    have hcd' : (c : ℝ) ≤ d := by exact_mod_cast hcd
    rw [sub_le_iff_le_add]
    rcases le_or_gt 1 (2 * (d - c) + q) with h1 | h1
    · exact extinctionProb_le_one.trans h1
    -- The generating function `f` of `Po(c)` satisfies `f s ≤ s` at `s = q + 2 (d - c)`.
    refine extinctionProb_le_of_pgf_le (by linarith) ?_
    have hlog : log q = d * (q - 1) := by rw [← hfix, log_exp, hfix]
    have hmono := neg_log_one_sub_mul_add_le (x := 1 - (2 * (d - c) + q)) (y := 1 - q)
      (by linarith) (by linarith) (by linarith)
    rw [sub_sub_cancel, sub_sub_cancel, hlog] at hmono
    rw [pgf_poissonMeasure, ← le_log_iff_exp_le (by linarith)]
    have hq1 : 0 < 1 - q := by linarith
    refine le_of_mul_le_mul_right ?_ hq1
    linarith
  refine LipschitzWith.of_dist_le_mul fun c d ↦ ?_
  rw [Real.dist_eq, NNReal.dist_eq, NNReal.coe_ofNat]
  rcases le_total c d with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (antitone_extinctionProb_poissonMeasure h)),
      abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 h)), neg_sub]
    exact key h
  · rw [abs_of_nonpos (sub_nonpos.2 (antitone_extinctionProb_poissonMeasure h)), neg_sub,
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
    exact key h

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
  -- `c q` is the slope of the generating function `s ↦ exp (c (s - 1))` at its fixed point `q`
  have hd : HasDerivAt (pgf id (poissonMeasure c)) (c * (poissonMeasure c).extinctionProb)
      (poissonMeasure c).extinctionProb := by
    rw [funext (pgf_poissonMeasure c)]
    convert (((hasDerivAt_id' _).sub_const 1).const_mul (c : ℝ)).exp using 1
    rw [exp_mul_extinctionProb_poissonMeasure_sub_one, mul_one, mul_comm]
  exact hd.deriv ▸ deriv_pgf_extinctionProb_lt_one (poissonMeasure_singleton_ne_one c one_ne_zero)
    ((extinctionProb_poissonMeasure_lt_one_iff c).2 hc)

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

end TauCeti.Probability
