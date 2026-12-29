/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# The one-variable inequality of Talagrand's induction

For every `u ≤ 1` there is an exponent `θ ∈ [0, 1]` with
`exp ((1 - θ) ^ 2 / 4) * u ^ (-θ) ≤ 2 - u`. This inequality optimizes the interpolation between a
section and a projection of a set in the inductive proofs of Talagrand's concentration inequalities
for product measures. There `u` is the ratio of the probabilities of the section and the projection,
and `u * (2 - u) ≤ 1` (`TauCeti.mul_two_sub_le_one`, `ENNReal.mul_two_sub_le_one`) closes the
induction. For `u < 0` the inequality still holds, with `θ = 0`.

The exponent used here is `θ = max 0 (2 * u - 1)`. It is a continuous function of `u`, so it may be
chosen measurably when `u` depends on a further variable.

## Main results

* `Real.exp_mul_rpow_neg_max_le`: the inequality for `θ = max 0 (2 * u - 1)`.
* `Real.exists_exp_mul_rpow_le`: the inequality for some `θ ∈ [0, 1]`.

## References

* M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2001, §4.2, p. 74, where `θ = 1 + 2 log u` for `u > exp (-1 / 2)`
  and `θ = 0` otherwise.
-/

public section

namespace Real

open Set

/-- **The one-variable inequality of Talagrand's induction**, with an explicit exponent: for
`u ≤ 1`, the exponent `θ = max 0 (2 * u - 1)` satisfies
`exp ((1 - θ) ^ 2 / 4) * u ^ (-θ) ≤ 2 - u`. -/
theorem exp_mul_rpow_neg_max_le {u : ℝ} (hu₁ : u ≤ 1) :
    exp ((1 - max 0 (2 * u - 1)) ^ 2 / 4) * u ^ (-max 0 (2 * u - 1)) ≤ 2 - u := by
  obtain h | h := le_total u (1 / 2)
  · have hexp : exp (1 / 4 : ℝ) ≤ 4 / 3 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
    rw [max_eq_left (by linarith), sub_zero, one_pow, neg_zero, rpow_zero, mul_one]
    linarith
  have hu : 0 < u := by linarith
  -- With `b = 1 - θ`, bound `exp (b ^ 2 / 4)` by a rational function and `u ^ (-θ)` by the
  -- weighted arithmetic-geometric mean inequality.
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (1 - u) := ⟨_, rfl⟩
  have hb₀ : 0 ≤ b := by linarith
  have hb₁ : b ≤ 1 := by linarith
  have hpow : u⁻¹ ^ (1 - b) ≤ (1 - b) * u⁻¹ + b := by
    simpa using geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hb₁) hb₀ (inv_nonneg.2 hu.le)
      zero_le_one (sub_add_cancel 1 b)
  have hsq : b ^ 2 / 4 < 1 := by nlinarith
  rw [max_eq_right (by linarith), show 2 * u - 1 = 1 - b by linarith, sub_sub_cancel,
    rpow_neg hu.le, ← inv_rpow hu.le]
  calc
    _ ≤ (1 - b ^ 2 / 4)⁻¹ * ((1 - b) * u⁻¹ + b) :=
      mul_le_mul (by simpa only [one_div] using
        exp_bound_div_one_sub_of_interval (by positivity) hsq) hpow
        (rpow_nonneg (inv_nonneg.2 hu.le) _) (inv_nonneg.2 (by linarith))
    _ ≤ 2 - u := by
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by linarith),
        show (1 - b) * u⁻¹ + b = ((1 - b) + b * u) / u by field_simp, div_le_iff₀ hu, hb]
      nlinarith [pow_nonneg (sub_nonneg.2 hu₁) 4]

/-- **The one-variable inequality of Talagrand's induction**: for `u ≤ 1` there is an exponent
`θ ∈ [0, 1]` with `exp ((1 - θ) ^ 2 / 4) * u ^ (-θ) ≤ 2 - u`. -/
theorem exists_exp_mul_rpow_le {u : ℝ} (hu₁ : u ≤ 1) :
    ∃ θ ∈ Icc (0 : ℝ) 1, exp ((1 - θ) ^ 2 / 4) * u ^ (-θ) ≤ 2 - u :=
  ⟨max 0 (2 * u - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩,
    exp_mul_rpow_neg_max_le hu₁⟩

end Real
