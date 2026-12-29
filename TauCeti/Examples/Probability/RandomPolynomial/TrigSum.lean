/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomPolynomial.TrigSum
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Zeros of the random cosine and of Dunnage's random trigonometric sums

We evaluate the mean number of zeros of a random trigonometric sum
(`ProbabilityTheory.HasLaw.lintegral_encard_trigSum_zeros_eq`) in two cases.

* Dunnage's sum `∑_{k = 1}^n (a_k cos (k t) + b_k sin (k t))`, with independent standard normal
  coefficients and `n ≥ 1`, has on average `2 √((n + 1) (2 n + 1) / 6)` zeros in `[0, 2π)`.
* The random cosine `a cos t + b sin t` is the case `n = 1`, where this number is `2`. This tests
  the formula against an exact count: whenever `(a, b) ≠ 0`, the function `a cos t + b sin t` has
  exactly two zeros in `[0, 2π)` (`Real.encard_setOf_mul_cos_add_mul_sin_eq_zero`).

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Bull. Amer. Math. Soc. (N.S.) 32 (1995), 1–37, §3.2.4.
* J. E. A. Dunnage, *The number of real zeros of a random trigonometric polynomial*,
  Proc. London Math. Soc. (3) 16 (1966), 53–84.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory.HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Dunnage's random trigonometric sum.** For `n ≥ 1` and independent standard normal coefficients
the sum `∑_{k = 1}^n (a_k cos (k t) + b_k sin (k t))` has on average `2 √((n + 1) (2 n + 1) / 6)`
zeros in `[0, 2π)`. The term of frequency `k + 1` has index `k : Fin n`. -/
theorem lintegral_encard_sum_cos_add_sin_zeros {n : ℕ}
    {c : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hc : HasLaw c (stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))) P) (hn : n ≠ 0) :
    ∫⁻ ω, {t ∈ Ico 0 (2 * π) | ∑ k : Fin n, (c ω (.inl k) * cos ((k + 1 : ℝ) * t) +
        c ω (.inr k) * sin ((k + 1 : ℝ) * t)) = 0}.encard ∂P =
      ENNReal.ofReal (2 * √((n + 1) * (2 * n + 1) / 6)) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hsum : ∑ k : Fin n, ((k : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
    rw [Fin.sum_univ_eq_sum_range fun k ↦ ((k : ℝ) + 1) ^ 2, eq_div_iff (by norm_num)]
    exact Finset.sum_range_natCast_add_one_sq_mul_six n
  have h := hc.lintegral_encard_trigSum_zeros_eq (σ := fun _ ↦ 1) (ν := fun k : Fin n ↦ (k : ℝ) + 1)
    (by simpa using hn') (measurableSet_Ico (a := 0) (b := 2 * π))
  simp only [one_mul, one_pow, mul_one, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, volume_Ico, sub_zero] at h
  rw [h, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The random cosine `a cos t + b sin t`, with independent standard normal `a` and `b`, has on
average `2` zeros in `[0, 2π)`. By `Real.encard_setOf_mul_cos_add_mul_sin_eq_zero` it has exactly
`2` whenever `a` and `b` are not both zero. -/
theorem lintegral_encard_cos_add_sin_zeros {c : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hc : HasLaw c (stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) P) :
    ∫⁻ ω, {t ∈ Ico 0 (2 * π) | c ω (.inl 0) * cos t + c ω (.inr 0) * sin t = 0}.encard ∂P = 2 := by
  have h := hc.lintegral_encard_sum_cos_add_sin_zeros one_ne_zero
  norm_num at h
  exact h

end ProbabilityTheory.HasLaw
