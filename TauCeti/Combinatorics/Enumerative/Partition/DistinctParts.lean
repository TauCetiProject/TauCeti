/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Complex.Taylor.FormalIdentity
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.NormOneSub
import TauCeti.Analysis.SpecialFunctions.Complex.Log.LambertSeries
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.RingTheory.QCalculus.RootOfUnity

/-!
# The generating function of partitions into distinct parts on the unit disc

Write `Q(n)` for the number of partitions of `n` into distinct parts and `P(q) = ∑ p(n) qⁿ` for
the partition generating function (`TauCeti.partitionGenFun`). On the open unit disc
`∑ Q(n) qⁿ = ∏_{k ≥ 1} (1 + qᵏ) = P(q) / P(q²)`, and the logarithm of this quotient is the
Lambert-type series `∑_{k ≥ 1} qᵏ / (k (1 - q²ᵏ))`.

The formal identity `∏ (1 + Xᵏ) ∏ (1 - Xᵏ) = ∏ (1 - X²ᵏ)` turns into the analytic one because
the Euler function `φ(q) = ∏ (1 - qᵏ)` has no zero on the disc, so the quotient
`φ(q²) / φ(q) = P(q) / P(q²)` is holomorphic there and equal to its Taylor series.

Comparing the series of the logarithm at `q` and at `‖q‖` term by term, and keeping the first
term, bounds `‖P(q) / P(q²)‖` by its value at `‖q‖` times
`exp (Re (q / (1 - q²)) - ‖q‖ / (1 - ‖q‖²))`.
At `q = e^{-(t + iθ)}` with `0 < t ≤ |θ| ≤ π` the exponent is at most `1 - 1 / (22t)`: this is
the estimate on the minor arcs in the circle method for `Q(n)`.

## Main results

* `TauCeti.hasSum_card_distincts_mul_pow`: `∑ Q(n) qⁿ = P(q) / P(q²)` for `‖q‖ < 1`.
* `TauCeti.partitionGenFun_div_eq_exp_tsum`: `P(q) / P(q²) = exp (∑_{k ≥ 1} qᵏ / (k (1 - q²ᵏ)))`.
* `TauCeti.norm_partitionGenFun_div_le`: `‖P(q) / P(q²)‖` is at most its value at `‖q‖`.
* `TauCeti.norm_partitionGenFun_div_le_mul_exp`: the comparison with the real axis.
* `TauCeti.norm_partitionGenFun_div_exp_neg_le_of_le_abs`: the explicit bound for `t ≤ |θ| ≤ π`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note VIII.24, pp. 579–580.
* F. W. J. Olver et al. (eds.), *NIST Handbook of Mathematical Functions*, Cambridge University
  Press, 2010, 26.10.2, p. 627.
-/

public section

open Complex Finset Metric
open scoped Real

namespace TauCeti

/-- The generating function of partitions into distinct parts is `P(q) / P(q²)` on the open unit
disc: `∑ Q(n) qⁿ = P(q) / P(q²)`. -/
theorem hasSum_card_distincts_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n ↦ (#(Nat.Partition.distincts n) : ℂ) * q ^ n)
      (partitionGenFun q / partitionGenFun (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  -- Formally, `(∑ Q(n) Xⁿ) ∏ (1 - Xᵏ) = ∏ (1 - X²ᵏ)`.
  have hF : Nat.Partition.distinctPartGenFun (1 : ℂ) * taylorSeries (eulerFunction : ℂ → ℂ) 0 =
      taylorSeries (fun w : ℂ ↦ eulerFunction (w ^ 2)) 0 := by
    have h := (IsPrimitiveRoot.neg_one 0 (by norm_num) : IsPrimitiveRoot (-1 : ℂ) 2)
      |>.prod_formalQPochhammerTail_pow_mul two_pos 1
    simp only [prod_range_succ, range_zero, prod_empty, pow_zero, pow_one, one_mul, one_pow,
      mul_one] at h
    rw [taylorSeries_eulerFunction, taylorSeries_eulerFunction_comp_pow 2 two_ne_zero,
      Nat.Partition.distinctPartGenFun_eq_formalQPochhammerTail, ← formalQPochhammerTail_one,
      mul_comm, h]
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ eulerFunction (w ^ 2)) (ball 0 1) :=
    differentiableOn_eulerFunction.comp (differentiable_pow 2).differentiableOn fun w hw ↦
      mem_ball_zero_iff.2 (norm_pow_lt_one (mem_ball_zero_iff.1 hw) two_ne_zero)
  convert differentiableOn_eulerFunction.hasSum_coeff_mul_pow_of_mul_taylorSeries_eq hdiff
    (fun w hw ↦ eulerFunction_ne_zero (mem_ball_zero_iff.1 hw)) hF (mem_ball_zero_iff.2 hq)
    using 1
  · ext n
    simp [Nat.Partition.coeff_distinctPartGenFun]
  · rw [eq_inv_of_mul_eq_one_left (partitionGenFun_mul_eulerFunction hq),
      eq_inv_of_mul_eq_one_left (partitionGenFun_mul_eulerFunction hq2), inv_div_inv]

/-- The modulus of `P(q) / P(q²)` at `q` is at most its modulus at `‖q‖`. Outside the open unit
disc both are `0`. -/
theorem norm_partitionGenFun_div_le (q : ℂ) :
    ‖partitionGenFun q / partitionGenFun (q ^ 2)‖ ≤
      ‖partitionGenFun (‖q‖ : ℂ) / partitionGenFun ((‖q‖ : ℂ) ^ 2)‖ := by
  rcases lt_or_ge ‖q‖ 1 with hq | hq
  · have hr := hasSum_re (hasSum_card_distincts_mul_pow (q := ‖q‖) (by rwa [norm_real, norm_norm]))
    refine ((hasSum_card_distincts_mul_pow hq).norm_le_of_bounded hr fun n ↦ ?_).trans
      (re_le_norm _)
    simp [← ofReal_pow]
  · rw [partitionGenFun_eq_zero_of_one_le_norm hq, zero_div, norm_zero]
    positivity

/-! ### The logarithm of `P(q) / P(q²)` -/

/-- On the open unit disc the series `∑_{k ≥ 1} qᵏ / (k (1 - q²ᵏ))` is the difference of the
Lambert series of `log P` at `q` and at `q²`. -/
private theorem hasSum_pow_div_mul_one_sub_pow_two_mul {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ q ^ (k + 1) / ((k + 1) * (1 - q ^ (2 * (k + 1)))))
      ((∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) -
        ∑' k : ℕ, (q ^ 2) ^ (k + 1) / ((k + 1) * (1 - (q ^ 2) ^ (k + 1)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  convert (summable_norm_pow_div_mul_one_sub_pow hq).of_norm.hasSum.sub
    (summable_norm_pow_div_mul_one_sub_pow hq2).of_norm.hasSum using 1
  ext k
  -- With `w = q ^ (k + 1)`, this is `w / (1 - w²) = w / (1 - w) - w² / (1 - w²)`.
  have hw : ‖q ^ (k + 1)‖ < 1 := norm_pow_lt_one hq k.succ_ne_zero
  have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [show (q ^ 2) ^ (k + 1) = (q ^ (k + 1)) ^ 2 by ring,
    show q ^ (2 * (k + 1)) = (q ^ (k + 1)) ^ 2 by ring]
  generalize q ^ (k + 1) = w at hw ⊢
  have h1 : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw
  have h2 : 1 + w ≠ 0 := by
    simpa [sub_eq_add_neg] using one_sub_ne_zero_of_norm_lt_one (x := -w) (by rwa [norm_neg])
  rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
  field_simp
  ring

/-- On the open unit disc `P(q) / P(q²)` is the exponential of the series
`∑_{k ≥ 1} qᵏ / (k (1 - q²ᵏ))`. -/
theorem partitionGenFun_div_eq_exp_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    partitionGenFun q / partitionGenFun (q ^ 2) =
      cexp (∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (2 * (k + 1))))) := by
  rw [partitionGenFun_eq_exp_tsum hq, partitionGenFun_eq_exp_tsum (norm_pow_lt_one hq two_ne_zero),
    ← Complex.exp_sub, (hasSum_pow_div_mul_one_sub_pow_two_mul hq).tsum_eq]

/-! ### Minor-arc bounds -/

/-- **Comparison of `P(q) / P(q²)` with its values on the real axis**:
`‖P(q) / P(q²)‖ ≤ ‖P(‖q‖) / P(‖q‖²)‖ exp (Re (q / (1 - q²)) - ‖q‖ / (1 - ‖q‖²))`. Outside the open
unit disc both sides are `0`. -/
theorem norm_partitionGenFun_div_le_mul_exp {q : ℂ} :
    ‖partitionGenFun q / partitionGenFun (q ^ 2)‖ ≤
      ‖partitionGenFun (‖q‖ : ℂ) / partitionGenFun ((‖q‖ : ℂ) ^ 2)‖ *
        Real.exp ((q / (1 - q ^ 2)).re - ‖q‖ / (1 - ‖q‖ ^ 2)) := by
  rcases le_or_gt 1 ‖q‖ with hq | hq
  · rw [partitionGenFun_eq_zero_of_one_le_norm hq, zero_div, norm_zero]
    positivity
  have hq' : ‖(‖q‖ : ℂ)‖ < 1 := by rwa [norm_real, norm_norm]
  -- The logarithms of both sides are the sums of real series, which are compared term by term.
  have hterm (k : ℕ) :
      ((‖q‖ : ℂ) ^ (k + 1) / ((k + 1) * (1 - (‖q‖ : ℂ) ^ (2 * (k + 1))))).re =
        ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (2 * (k + 1)))) := by
    exact_mod_cast ofReal_re (‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (2 * (k + 1)))))
  have h := norm_exp_le_norm_exp_mul_exp_of_hasSum (hasSum_pow_div_mul_one_sub_pow_two_mul hq)
    (hasSum_pow_div_mul_one_sub_pow_two_mul hq') 0 fun k hk ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [hterm]
      exact (re_le_norm _).trans (norm_pow_div_mul_one_sub_pow_le hq _ _)
  rw [hterm] at h
  simp only [zero_add, pow_one, mul_one, Nat.cast_zero, one_mul] at h
  rwa [partitionGenFun_div_eq_exp_tsum hq, partitionGenFun_div_eq_exp_tsum hq',
    (hasSum_pow_div_mul_one_sub_pow_two_mul hq).tsum_eq,
    (hasSum_pow_div_mul_one_sub_pow_two_mul hq').tsum_eq]

/-- **Explicit minor-arc bound for distinct parts**:
`‖P(q) / P(q²)‖ ≤ ‖P(e^{-t}) / P(e^{-2t})‖ exp (1 - 1 / (22t))` at `q = e^{-(t + iθ)}` with
`t ≤ |θ| ≤ π`. For `t ≤ 0` both sides are `0`. -/
theorem norm_partitionGenFun_div_exp_neg_le_of_le_abs {t θ : ℝ} (hθ1 : t ≤ |θ|) (hθ2 : |θ| ≤ π) :
    ‖partitionGenFun (cexp (-(t + θ * I))) / partitionGenFun (cexp (-(t + θ * I)) ^ 2)‖ ≤
      ‖partitionGenFun (Real.exp (-t)) / partitionGenFun ((Real.exp (-t) : ℂ) ^ 2)‖ *
        Real.exp (1 - 1 / (22 * t)) := by
  have hq : ‖cexp (-(t + θ * I))‖ = Real.exp (-t) := by simp [norm_exp]
  -- If the exponent on the right is nonnegative, then `‖D(q)‖ ≤ ‖D(‖q‖)‖` is enough.
  rcases le_or_gt (1 / (22 * t)) 1 with h | h
  · refine (norm_partitionGenFun_div_le _).trans ?_
    rw [hq]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sub_nonneg.2 h))
  rw [one_div, one_lt_inv_iff₀] at h
  have ht0 : 0 < t := by linarith [h.1]
  refine norm_partitionGenFun_div_le_mul_exp.trans ?_
  rw [hq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have hA := re_exp_div_one_sub_exp_sq_le ht0 (by linarith [h.2]) hθ1 hθ2
  have hB := one_div_sub_one_div_two_le_exp_neg_div_one_sub_exp_neg_sq t
  have : 5 / (11 * t) - (1 / t - 1) / 2 = 1 / 2 - 1 / (22 * t) := by
    field_simp
    ring
  linarith

end TauCeti
