/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Probability.LittlewoodOfford.Concentration
import TauCeti.Analysis.Complex.GridCover

/-!
# Rounding the weights of a concentrated random walk

Tao and Vu begin the proof of their inverse Littlewood–Offord theorem with a reduction. Let the
random walk `∑ᵢ vᵢ xᵢ` with `n` steps of law `ν` have small ball probability `p_{β,x}(v) ≥ p` at
radius `β > 0`. First, the steps are truncated: replacing `ν` by the conditional measure
`ν[|closedBall 0 T]` lowers the small ball probability by at most `n P(|x| > T)`. Second, the
weights are rescaled by `(2 β)⁻¹`, which turns radius `β` into radius `1 / 2`. Third, the rescaled
weights are rounded to the Gaussian lattice `h (ℤ + ℤ i)`, moving each of them by at most `h`.
When the disc `|x| ≤ T` has positive mass, `ν[|closedBall 0 T]` is the law of the steps
conditioned on it. These conditioned steps are bounded by `T`, so the conditioned walk then moves
by at most `T n h`, and for the conditioned steps the rounded weights `V` have small ball
probability at radius `1 / 2 + T n h` at least `p_{β,x}(v) - n P(|x| > T)`. Finally Lemma 4.3 of
Tao and Vu, `TauCeti.Probability.smallBallProb_le_ofReal_exp_mul`, bounds this small ball
probability by the concentration probability:
`p_{β,x}(v) ≤ exp(π (1 / 2 + T n h)²) P_1(V) + n P(|x| > T)`, with `P_1` computed for
`ν[|closedBall 0 T]`. When the disc is null, `ν[|closedBall 0 T]` is the zero measure; the same
bound then holds because with at least one weight the tail term `n P(|x| > T) = n` alone covers
it, and with no weights `P_1(V) = 1`. Tao and Vu choose `T ≥ 0` and `h` with `T n h ≤ 1 / 2`, so
that `P_1(V) ≥ exp(-π) (p - n P(|x| > T))`, and then prove the inverse theorem for weight vectors
on a fixed lattice whose concentration probability is large.

## Main results

* `TauCeti.Probability.smallBallProb_le_ofReal_exp_mul_concentrationProb_of_sum_norm_sub_le`: for
  steps whose law `ν` is a probability measure and which are almost surely bounded by `T`, every
  scalar `c ∈ ℂ` (including `c = 0`) and `T ∑ᵢ ‖c vᵢ - Vᵢ‖ ≤ δ`,
  `p_{r,x}(v) ≤ exp(π (‖c‖ r + δ)²) P_1(V)` at every radius `r`.
* `TauCeti.Probability.exists_smallBallProb_le_ofReal_exp_mul_concentrationProb_cond_add`: for
  any probability measure `ν` and `h > 0`, some Gaussian lattice vector `V ∈ h (ℤ + ℤ i)ⁿ` lies
  within `h` of `(2 β)⁻¹ v` in every coordinate and satisfies
  `p_{β,x}(v) ≤ exp(π (1 / 2 + T n h)²) P_1(V) + n P(|x| > T)`, where `P_1` is computed for the
  conditional measure `ν[|closedBall 0 T]` (the zero measure if the disc `|x| ≤ T` is null).

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, the reduction opening §10 (the truncation (29), the rounding and the application of
  Lemma 4.3), https://arxiv.org/abs/0708.2895.
-/

public section

open Complex MeasureTheory Metric ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **Rescaling and moving the weights.** Let the steps have a law `ν` that is a probability
measure, let them be almost surely bounded by `T`, let `c ∈ ℂ` be any scalar (including `c = 0`)
and let `V` be a weight vector with `T ∑ᵢ ‖c vᵢ - Vᵢ‖ ≤ δ`. Then at every radius `r`,
`p_{r,x}(v) ≤ exp(π (‖c‖ r + δ)²) P_1(V)`. -/
theorem smallBallProb_le_ofReal_exp_mul_concentrationProb_of_sum_norm_sub_le (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {T : ℝ} (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ T) (c : ℂ) {v V : ι → ℂ} {δ : ℝ}
    (hvV : T * ∑ i, ‖c * v i - V i‖ ≤ δ) (r : ℝ) :
    smallBallProb ν v r ≤
      ENNReal.ofReal (rexp (π * (‖c‖ * r + δ) ^ 2) * concentrationProb ν 1 V) := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- Pass through the walk with zero weights, whose small ball probability at radius `0` is `1`.
    calc smallBallProb ν v r ≤ smallBallProb ν (0 : ι → ℂ) 0 :=
          (smallBallProb_le_one ν v r).trans (smallBallProb_zero ν le_rfl).ge
      _ ≤ smallBallProb ν V (0 + δ) :=
          smallBallProb_le_smallBallProb_add ν hν (by simpa using hvV) 0
      _ ≤ _ := by simpa using smallBallProb_le_ofReal_exp_mul ν V δ
  -- Scaling by `c ≠ 0` turns radius `r` into `‖c‖ r`, and moving the weights to `V` costs `δ`.
  rw [← smallBallProb_smul ν hc v r]
  exact (smallBallProb_le_smallBallProb_add ν hν hvV _).trans
    (smallBallProb_le_ofReal_exp_mul ν V _)

/-- **Reduction to lattice weights with a large concentration probability** (Tao–Vu, the
reduction opening §10). Let `ν` be a probability measure on `ℂ`, let `h > 0` and let `n` be the
number of weights. Some vector `V` of the Gaussian lattice `h (ℤ + ℤ i)ⁿ`, with coordinates
`Vᵢ = h gᵢ` for Gaussian integers `gᵢ`, lies within `h` of `(2 β)⁻¹ v` in every coordinate and
satisfies `p_{β,x}(v) ≤ exp(π (1 / 2 + T n h)²) P_1(V) + n P(|x| > T)`, where `P_1(V)` is the
concentration probability for the conditional measure `ν[|closedBall 0 T]`. When the disc
`|x| ≤ T` has positive mass, this is the law of the steps conditioned on `|x| ≤ T`; when the disc
is null, it is the zero measure, and with at least one weight the tail term `n P(|x| > T) = n`
alone covers the bound. For `T ≥ 0` and `T n h ≤ 1 / 2` the factor is at most `exp(π)`. -/
theorem exists_smallBallProb_le_ofReal_exp_mul_concentrationProb_cond_add (ν : Measure ℂ)
    [IsProbabilityMeasure ν] (T : ℝ) {h : ℝ} (hh : 0 < h) (v : ι → ℂ) (β : ℝ) :
    ∃ g : ι → GaussianInt, (∀ i, ‖v i / (2 * β) - h * (g i : ℂ)‖ ≤ h) ∧
      smallBallProb ν v β ≤ ENNReal.ofReal (rexp (π * (1 / 2 + T * Fintype.card ι * h) ^ 2) *
        concentrationProb (ν[|closedBall 0 T]) 1 fun i ↦ h * (g i : ℂ)) +
        Fintype.card ι * ν (closedBall 0 T)ᶜ := by
  -- Round the real and imaginary parts of `(2 β)⁻¹ vᵢ / h` to the nearest integers.
  set g : ι → GaussianInt :=
    fun i ↦ ⟨round ((v i / (2 * β)).re / h), round ((v i / (2 * β)).im / h)⟩
  have hround (i : ι) : ‖v i / (2 * β) - h * (g i : ℂ)‖ ≤ h := by
    rw [GaussianInt.toComplex_def]
    exact Complex.norm_sub_mul_round_le _ hh
  refine ⟨g, hround, ?_⟩
  by_cases hT : ν (closedBall 0 T) = 0
  · -- If the disc is null, then the error term `n P(|x| > T) = n` is at least `1` unless there
    -- are no weights, and with no weights the walk is `0` and `P_1(V) = 1`.
    refine (smallBallProb_le_one ν v β).trans ?_
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [concentrationProb_of_isEmpty, mul_one]
      exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity)))
    · rw [prob_compl_eq_one_sub measurableSet_closedBall, hT, tsub_zero, mul_one]
      exact le_add_left (by exact_mod_cast Fintype.card_pos)
  have := cond_isProbabilityMeasure (s := closedBall (0 : ℂ) T) hT
  have hT0 : 0 ≤ T := by
    by_contra hneg
    exact hT (by rw [closedBall_eq_empty.2 (not_le.1 hneg), measure_empty])
  -- The conditioned steps are bounded by `T`.
  have hbdd : ∀ᵐ x ∂ν[|closedBall 0 T], ‖x‖ ≤ T := by
    filter_upwards [ae_cond_mem measurableSet_closedBall] with x hx
    simpa using hx
  -- Rounding moves the conditioned walk by at most `T n h`.
  have hsum : T * ∑ i, ‖(2 * (β : ℂ))⁻¹ * v i - h * (g i : ℂ)‖ ≤ T * Fintype.card ι * h := by
    calc T * ∑ i, ‖(2 * (β : ℂ))⁻¹ * v i - h * (g i : ℂ)‖ ≤ T * ∑ _i : ι, h := by
          gcongr with i
          rw [inv_mul_eq_div]
          exact hround i
      _ = T * Fintype.card ι * h := by simp [mul_assoc]
  -- The rescaled radius `‖(2 β)⁻¹‖ β` is `1 / 2`, `-1 / 2` or `0`.
  have hexp : π * (‖(2 * (β : ℂ))⁻¹‖ * β + T * Fintype.card ι * h) ^ 2 ≤
      π * (1 / 2 + T * Fintype.card ι * h) ^ 2 := by
    have hb : |‖(2 * (β : ℂ))⁻¹‖ * β| ≤ 1 / 2 := by
      rcases eq_or_ne β 0 with rfl | hβ
      · norm_num
      simp [abs_mul, Complex.norm_real, mul_comm, hβ]
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    have hδ : 0 ≤ T * Fintype.card ι * h := by positivity
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith)) pi_pos.le
  refine (smallBallProb_le_smallBallProb_cond_add ν v β _).trans (add_le_add_left ?_ _)
  refine (smallBallProb_le_ofReal_exp_mul_concentrationProb_of_sum_norm_sub_le _ hbdd _ hsum
    β).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hexp) (concentrationProb_nonneg _ _ _)

end TauCeti.Probability
