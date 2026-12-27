/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomPolynomial.TrigSum
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Zeros of the random cosine and of Dunnage's random trigonometric sums

We evaluate the mean number of zeros of a random trigonometric sum
(`ProbabilityTheory.HasLaw.lintegral_encard_trigSum_zeros_eq`) in two cases.

* Dunnage's sum `∑_{k = 1}^n (a_k cos (k t) + b_k sin (k t))`, with independent standard normal
  coefficients and `n ≥ 1`, has on average `2 √((n + 1) (2 n + 1) / 6)` zeros in `[0, 2π)`.
* The random cosine `a cos t + b sin t` is the case `n = 1`, where this number is `2`. This tests
  the formula against an exact count: whenever `(a, b) ≠ 0`, the function `a cos t + b sin t` has
  exactly two zeros in `[0, 2π)`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Bull. Amer. Math. Soc. (N.S.) 32 (1995), 1–37, §3.2.4.
* J. E. A. Dunnage, *The number of real zeros of a random trigonometric polynomial*,
  Proc. London Math. Soc. (3) 16 (1966), 53–84.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Examples.TrigSum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Dunnage's random trigonometric sum.** For `n ≥ 1` and independent standard normal coefficients
the sum `∑_{k = 1}^n (a_k cos (k t) + b_k sin (k t))` has on average `2 √((n + 1) (2 n + 1) / 6)`
zeros in `[0, 2π)`. The term of frequency `k + 1` has index `k : Fin n`. -/
theorem lintegral_encard_sum_cos_add_sin_zeros {n : ℕ} (hn : n ≠ 0)
    {c : Ω → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hc : HasLaw c (stdGaussian (EuclideanSpace ℝ (Fin n ⊕ Fin n))) P) :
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
average `2` zeros in `[0, 2π)`. By `TauCeti.Examples.TrigSum.encard_cos_add_sin_zeros` it has
exactly `2` whenever `a` and `b` are not both zero. -/
theorem lintegral_encard_cos_add_sin_zeros {c : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hc : HasLaw c (stdGaussian (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) P) :
    ∫⁻ ω, {t ∈ Ico 0 (2 * π) | c ω (.inl 0) * cos t + c ω (.inr 0) * sin t = 0}.encard ∂P = 2 := by
  have h := lintegral_encard_sum_cos_add_sin_zeros one_ne_zero hc
  norm_num at h
  exact h

/-- The function `a cos t + b sin t` vanishes at some point of `[0, π)`. -/
private theorem exists_mem_Ico_cos_add_sin_eq_zero (a b : ℝ) :
    ∃ t ∈ Ico 0 π, a * cos t + b * sin t = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, ⟨le_rfl, pi_pos⟩, by simp⟩
  have hf : ContinuousOn (fun t ↦ a * cos t + b * sin t) (uIcc 0 π) := by fun_prop
  obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hf (show (0 : ℝ) ∈ _ by
    simp [mem_uIcc, le_total])
  rw [uIcc_of_le pi_pos.le] at ht
  refine ⟨t, ⟨ht.1, ht.2.lt_of_ne ?_⟩, h0⟩
  rintro rfl
  simp [ha] at h0

/-- If `a` and `b` are not both zero, then `a cos t + b sin t` has exactly two zeros in `[0, 2π)`.
-/
theorem encard_cos_add_sin_zeros {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {t ∈ Ico 0 (2 * π) | a * cos t + b * sin t = 0}.encard = 2 := by
  obtain ⟨s, ⟨hs0, hsπ⟩, hs⟩ := exists_mem_Ico_cos_add_sin_eq_zero a b
  have hset : {t ∈ Ico 0 (2 * π) | a * cos t + b * sin t = 0} = {s, s + π} := by
    ext t
    simp only [mem_ofPred_eq, mem_Ico, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨ht0, ht⟩, h⟩
      -- Two zeros differ by a zero of the sine, because `(a, b) ≠ 0`.
      have hsin : sin (t - s) = 0 := by
        rw [sin_sub]
        rcases hab with ha | hb
        · exact mul_left_cancel₀ ha (by linear_combination sin t * hs - sin s * h)
        · exact mul_left_cancel₀ hb (by linear_combination cos s * h - cos t * hs)
      obtain hts | hts := lt_or_ge (t - s) π
      · left
        linarith [(sin_eq_zero_iff_of_lt_of_lt (by linarith) hts).1 hsin]
      · right
        have hsin' : sin (t - s - π) = 0 := by rw [sin_sub_pi, hsin, neg_zero]
        linarith [(sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hsin']
    · rintro (rfl | rfl)
      · exact ⟨⟨hs0, by linarith⟩, hs⟩
      · refine ⟨⟨by positivity, by linarith⟩, ?_⟩
        rw [cos_add_pi, sin_add_pi]
        linear_combination -hs
  rw [hset, encard_pair (by simp [pi_ne_zero])]

end TauCeti.Examples.TrigSum
