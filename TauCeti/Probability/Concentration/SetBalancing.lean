/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Concentration.SubgaussianTail

/-!
# Set balancing

Let `A` be an `r × n` real matrix with entries in `[-1, 1]`, `n ≥ 1`, and let `X₁, …, Xₙ` be
independent centred random variables with values in `[-1, 1]`, for instance fair random signs.
Then with probability at least `1 - 2 / r` every row sum `∑ⱼ Aᵢⱼ Xⱼ` is less than `√(4 n log r)`
in absolute value. For a zero-one matrix, whose rows are the indicators of `r` subsets of `n`
points, and fair signs, this says that a random two-colouring of the points balances every subset
up to `√(4 n log r)`.

By Hoeffding's lemma each `Xⱼ` is sub-Gaussian with variance proxy `1`, and each row of `A` has
squared Euclidean norm at most `n`, so each row sum has the two-sided tail
`2 exp (-4 n log r / (2n)) = 2 / r²`; the union bound over the `r` rows gives `2 / r`
(`ProbabilityTheory.iIndepFun.measureReal_exists_abs_sum_mul_ge_le_of_sum_sq_le`).

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_exists_abs_sum_ge_le`: the set-balancing bound
  `P(∃ i, √(4 n log r) ≤ |∑ⱼ Aᵢⱼ Xⱼ|) ≤ 2 / r`.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University
  Press (2017), §4.4, Theorem 4.11, stated there for a zero-one matrix and fair signs.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] {μ : Measure Ω}

/-- **Set balancing.** Let `A` be a real matrix with `r` rows and `n ≥ 1` columns whose entries
lie in `[-1, 1]`, and let the `Xⱼ` be independent, centred, with values in `[-1, 1]` almost surely.
Then the probability that some row sum `∑ⱼ Aᵢⱼ Xⱼ` is at least `√(4 n log r)` in absolute value
is at most `2 / r`. -/
theorem measureReal_exists_abs_sum_ge_le [Nonempty n] {X : n → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX_meas : ∀ j, AEMeasurable (X j) μ) (hX_mem : ∀ j, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (-1) 1)
    (hX_mean : ∀ j, μ[X j] = 0) {A : Matrix m n ℝ} (hA : ∀ i j, |A i j| ≤ 1) :
    μ.real {ω | ∃ i, √(4 * Fintype.card n * log (Fintype.card m)) ≤ |∑ j, A i j * X j ω|} ≤
      2 / Fintype.card m := by
  have := h_indep.isProbabilityMeasure
  -- With no rows the event is empty and the bound is `2 / 0 = 0`.
  cases isEmpty_or_nonempty m with
  | inl _ => simp
  | inr _ =>
  have hr : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  -- Hoeffding's lemma: each coordinate has variance proxy `((1 - (-1)) / 2) ^ 2 = 1`.
  have hsub (j : n) : HasSubgaussianMGF (X j) 1 μ := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hX_meas j) (hX_mem j) (hX_mean j)
    have hproxy : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = 1 := by
      rw [← NNReal.coe_inj]
      norm_num
    rwa [hproxy] at h
  -- Each row has squared Euclidean norm at most `n`.
  have hrow (i : m) : ∑ j, A i j ^ 2 ≤ ((Fintype.card n : ℝ≥0) : ℝ) := by
    have hle (j : n) : A i j ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hA i j)
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle j
  refine (h_indep.measureReal_exists_abs_sum_mul_ge_le_of_sum_sq_le hsub hrow
    (sqrt_nonneg _)).trans_eq ?_
  -- At the threshold `√(4 n log r)` each row contributes `2 exp (-2 log r) = 2 / r²`.
  have hexp : exp (-√(4 * Fintype.card n * log (Fintype.card m)) ^ 2 /
      (2 * (((1 : ℝ≥0) : ℝ) * ((Fintype.card n : ℝ≥0) : ℝ)))) = ((Fintype.card m : ℝ) ^ 2)⁻¹ := by
    rw [sq_sqrt (by positivity), NNReal.coe_one, NNReal.coe_natCast, one_mul,
      show -(4 * Fintype.card n * log (Fintype.card m)) / (2 * Fintype.card n) =
        -(2 * log (Fintype.card m)) by field_simp; ring,
      exp_neg, two_mul, exp_add, exp_log hr, sq]
  rw [hexp]
  field_simp

end ProbabilityTheory.iIndepFun
