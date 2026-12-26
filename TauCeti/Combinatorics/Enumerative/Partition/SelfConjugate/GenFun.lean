/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.DistinctParts
public import TauCeti.Combinatorics.Enumerative.Partition.SelfConjugate.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.Taylor.FormalIdentity
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.NormOneSub
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecificLimits.OddGeometric
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# The generating function of self-conjugate partitions on the unit disc

Write `sc(n)` for the number of self-conjugate partitions of `n` and `P(q) = ∑ p(n) qⁿ` for the
partition generating function (`TauCeti.partitionGenFun`). On the open unit disc
`∑ sc(n) qⁿ = ∏_{k ≥ 0} (1 + q^{2k+1}) = P(q) P(q⁴) / P(q²)²`.

Formally, `∏ (1 + X^{2k+1}) ∏ (1 + X^{2k+2}) = ∏ (1 + Xᵏ)`, and with the identity
`∏ (1 + Xᵏ) ∏ (1 - Xᵏ) = ∏ (1 - X²ᵏ)` for distinct parts this gives
`(∑ sc(n) Xⁿ) E(X) E(X⁴) = E(X²)²` for Euler's product `E(X) = ∏ (1 - Xᵏ)`. The Euler function
has no zero on the disc, so this turns into the analytic identity.

The modulus of the product is `∏_k ‖1 + q^{2k+1}‖`. Comparing it factor by factor with the
product at `‖q‖` by `Complex.norm_one_add_le_mul_exp`, and summing the exponents, bounds
`‖P(q) P(q⁴) / P(q²)²‖` by its value at `‖q‖` times
`exp ((Re (q / (1 - q²)) - ‖q‖ / (1 - ‖q‖²)) / 6)`. At `q = e^{-(t + iθ)}` with
`0 < t ≤ |θ| ≤ π` the exponent is at most `1 - 1 / (132t)`: this is the estimate on the minor arcs
in the circle method for `sc(n)`.

## Main results

* `Nat.Partition.mk_card_selfConjugates_mul_expand_two`: the formal identity
  `(∑ sc(n) Xⁿ) (∑ Q(n) X²ⁿ) = ∑ Q(n) Xⁿ`, with `Q(n)` the number of partitions into distinct
  parts.
* `Nat.Partition.mk_card_selfConjugates_mul_pentagonalSeries_mul_expand_four`: the formal
  identity `(∑ sc(n) Xⁿ) E(X) E(X⁴) = E(X²)²`.
* `TauCeti.hasSum_card_selfConjugates_mul_pow`: `∑ sc(n) qⁿ = P(q) P(q⁴) / P(q²)²` for `‖q‖ < 1`.
* `TauCeti.norm_selfConjugates_genFun_le`: `‖P(q) P(q⁴) / P(q²)²‖` is at most its value at `‖q‖`.
* `TauCeti.hasProd_one_add_pow_two_mul_add_one`: `P(q) P(q⁴) / P(q²)² = ∏_k (1 + q^{2k+1})`.
* `TauCeti.selfConjugates_genFun_eq_exp_tsum`:
  `P(q) P(q⁴) / P(q²)² = exp (∑_k log (1 + q^{2k+1}))`.
* `TauCeti.norm_selfConjugates_genFun_le_mul_exp`: the comparison with the real axis.
* `TauCeti.norm_selfConjugates_genFun_exp_neg_le_of_le_abs`: the explicit bound for
  `t ≤ |θ| ≤ π`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  (1.80), p. 63.
* F. W. J. Olver et al. (eds.), *NIST Handbook of Mathematical Functions*, Cambridge University
  Press, 2010, 26.10.2, p. 627.
-/

public section

open Complex Finset Metric PowerSeries
open scoped Real PowerSeries.WithPiTopology

namespace Nat.Partition

/-- Formally, `(∑ sc(n) Xⁿ) (∑ Q(n) X²ⁿ) = ∑ Q(n) Xⁿ` over every commutative ring, where `sc(n)`
counts the self-conjugate partitions of `n` and `Q(n)` the partitions of `n` into distinct
parts. -/
theorem mk_card_selfConjugates_mul_expand_two (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (#(selfConjugates n) : R)) *
        expand 2 two_ne_zero (distinctPartGenFun (1 : R)) =
      distinctPartGenFun 1 := by
  -- The factors `1 + X^{2k+1}` and `1 + X^{2k+2}` are the factors `1 + Xᵏ` at odd and at even
  -- exponents; compare the products for the discrete topology on `R`.
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hQ : HasProd (fun j : ℕ ↦ (1 + X ^ (j + 1) : R⟦X⟧)) (distinctPartGenFun 1) := by
    rw [distinctPartGenFun_eq_formalQPochhammerTail]
    exact (TauCeti.hasProd_formalQPochhammerTail (-1 : R)).congr_fun fun j ↦ by simp
  have hQ2 := hQ.map (expand 2 two_ne_zero) (WithPiTopology.continuous_expand 2 two_ne_zero)
  refine ((hasProd_selfConjugates R).even_mul_odd (f := fun j ↦ (1 + X ^ (j + 1) : R⟦X⟧))
    (hQ2.congr_fun fun k ↦ ?_)).unique hQ
  simp only [Function.comp_apply, map_add, map_one, map_pow, expand_X, ← pow_mul]
  ring

/-- Formally, `(∑ sc(n) Xⁿ) E(X) E(X⁴) = E(X²)²` over every commutative ring, where `sc(n)` counts
the self-conjugate partitions of `n` and `E(X) = ∏_{k ≥ 1} (1 - Xᵏ)` is Euler's product. -/
theorem mk_card_selfConjugates_mul_pentagonalSeries_mul_expand_four (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (#(selfConjugates n) : R)) * pentagonalSeries R *
        expand 4 four_ne_zero (pentagonalSeries R) =
      expand 2 two_ne_zero (pentagonalSeries R) ^ 2 := by
  have hA := mk_card_selfConjugates_mul_expand_two R
  have hB := distinctPartGenFun_one_mul_pentagonalSeries R
  -- `E(X⁴)` is `E(X²)` expanded by `2`, which is `Q(X²) E(X²)`.
  have h4 : expand 4 four_ne_zero (pentagonalSeries R) =
      expand 2 two_ne_zero (distinctPartGenFun 1) * expand 2 two_ne_zero (pentagonalSeries R) := by
    rw [← map_mul, hB, ← expand_mul]
  rw [h4]
  linear_combination (pentagonalSeries R * expand 2 two_ne_zero (pentagonalSeries R)) * hA +
    expand 2 two_ne_zero (pentagonalSeries R) * hB

end Nat.Partition

namespace TauCeti

/-- The generating function of self-conjugate partitions is `P(q) P(q⁴) / P(q²)²` on the open unit
disc: `∑ sc(n) qⁿ = P(q) P(q⁴) / P(q²)²`. -/
theorem hasSum_card_selfConjugates_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n ↦ (#(Nat.Partition.selfConjugates n) : ℂ) * q ^ n)
      (partitionGenFun q * partitionGenFun (q ^ 4) / partitionGenFun (q ^ 2) ^ 2) := by
  have hdiff (k : ℕ) (hk : k ≠ 0) :
      DifferentiableOn ℂ (fun w : ℂ ↦ eulerFunction (w ^ k)) (ball 0 1) :=
    differentiableOn_eulerFunction.comp (differentiable_pow k).differentiableOn fun w hw ↦
      mem_ball_zero_iff.2 (norm_pow_lt_one (mem_ball_zero_iff.1 hw) hk)
  have hne (k : ℕ) (hk : k ≠ 0) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : eulerFunction (w ^ k) ≠ 0 :=
    eulerFunction_ne_zero (norm_pow_lt_one (mem_ball_zero_iff.1 hw) hk)
  -- Formally, `(∑ sc(n) Xⁿ) T(φ(w) φ(w⁴)) = T(φ(w²)²)` for the Taylor series `T` at `0`.
  have hF : PowerSeries.mk (fun n ↦ (#(Nat.Partition.selfConjugates n) : ℂ)) *
      taylorSeries ((eulerFunction : ℂ → ℂ) * fun w ↦ eulerFunction (w ^ 4)) 0 =
      taylorSeries ((fun w : ℂ ↦ eulerFunction (w ^ 2)) * fun w ↦ eulerFunction (w ^ 2)) 0 := by
    rw [taylorSeries_mul analyticAt_eulerFunction_zero (analyticAt_eulerFunction_comp_pow 4),
      taylorSeries_mul (analyticAt_eulerFunction_comp_pow 2) (analyticAt_eulerFunction_comp_pow 2),
      taylorSeries_eulerFunction, taylorSeries_eulerFunction_comp_pow 4 four_ne_zero,
      taylorSeries_eulerFunction_comp_pow 2 two_ne_zero, ← mul_assoc, ← sq]
    exact Nat.Partition.mk_card_selfConjugates_mul_pentagonalSeries_mul_expand_four ℂ
  convert (differentiableOn_eulerFunction.mul
    (hdiff 4 four_ne_zero)).hasSum_coeff_mul_pow_of_mul_taylorSeries_eq
    ((hdiff 2 two_ne_zero).mul (hdiff 2 two_ne_zero))
    (fun w hw ↦ mul_ne_zero (by simpa using hne 1 one_ne_zero w hw) (hne 4 four_ne_zero w hw)) hF
    (mem_ball_zero_iff.2 hq)
    using 1
  · ext n
    simp
  · rw [eq_inv_of_mul_eq_one_left (partitionGenFun_mul_eulerFunction hq),
      eq_inv_of_mul_eq_one_left
        (partitionGenFun_mul_eulerFunction (norm_pow_lt_one hq four_ne_zero)),
      eq_inv_of_mul_eq_one_left
        (partitionGenFun_mul_eulerFunction (norm_pow_lt_one hq two_ne_zero))]
    simp only [Pi.mul_apply, inv_pow, div_eq_mul_inv, mul_inv, inv_inv]
    ring

/-- The modulus of `P(q) P(q⁴) / P(q²)²` at `q` is at most its modulus at `‖q‖`. Outside the open
unit disc both are `0`. -/
theorem norm_selfConjugates_genFun_le (q : ℂ) :
    ‖partitionGenFun q * partitionGenFun (q ^ 4) / partitionGenFun (q ^ 2) ^ 2‖ ≤
      ‖partitionGenFun (‖q‖ : ℂ) * partitionGenFun ((‖q‖ : ℂ) ^ 4) /
          partitionGenFun ((‖q‖ : ℂ) ^ 2) ^ 2‖ := by
  rcases lt_or_ge ‖q‖ 1 with hq | hq
  · have hr := hasSum_re
      (hasSum_card_selfConjugates_mul_pow (q := ‖q‖) (by rwa [norm_real, norm_norm]))
    refine ((hasSum_card_selfConjugates_mul_pow hq).norm_le_of_bounded hr fun n ↦ ?_).trans
      (re_le_norm _)
    simp [← ofReal_pow]
  · rw [partitionGenFun_eq_zero_of_one_le_norm hq, zero_mul, zero_div, norm_zero]
    positivity

/-! ### The product over odd exponents -/

/-- On the open unit disc, `P(q) P(q⁴) / P(q²)² = ∏_{k ≥ 0} (1 + q^{2k+1})`. -/
theorem hasProd_one_add_pow_two_mul_add_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 * k + 1))
      (partitionGenFun q * partitionGenFun (q ^ 4) / partitionGenFun (q ^ 2) ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  -- `1 + w = (1 - w)⁻¹ (1 - w²)` with `w = q^{2k+1}`, and both factors have known products.
  have h2 := partitionGenFun_ne_zero hq2
  have h4 := partitionGenFun_ne_zero (norm_pow_lt_one hq2 two_ne_zero)
  have h := (hasProd_inv_one_sub_pow_two_mul_add_one hq).mul
    ((hasProd_inv_one_sub_pow_two_mul_add_one hq2).inv₀ (div_ne_zero h2 h4))
  have hval : partitionGenFun q / partitionGenFun (q ^ 2) *
      (partitionGenFun (q ^ 2) / partitionGenFun ((q ^ 2) ^ 2))⁻¹ =
      partitionGenFun q * partitionGenFun (q ^ 4) / partitionGenFun (q ^ 2) ^ 2 := by
    rw [← pow_mul] at h4 ⊢
    field_simp
  rw [hval] at h
  refine h.congr_fun fun k ↦ ?_
  have hk : 1 - q ^ (2 * k + 1) ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (Nat.succ_ne_zero _))
  rw [inv_inv, ← pow_mul, mul_comm 2 (2 * k + 1), pow_mul]
  field_simp
  ring

/-- The terms `log (1 + q^{2k+1})` are summable on the open unit disc. -/
theorem summable_log_one_add_pow_two_mul_add_one {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ Complex.log (1 + q ^ (2 * k + 1)) :=
  summable_log_one_add_of_summable (hasSum_pow_two_mul_add_one hq).summable

/-- On the open unit disc `P(q) P(q⁴) / P(q²)²` is the exponential of
`∑_{k ≥ 0} log (1 + q^{2k+1})`. -/
theorem selfConjugates_genFun_eq_exp_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    partitionGenFun q * partitionGenFun (q ^ 4) / partitionGenFun (q ^ 2) ^ 2 =
      cexp (∑' k : ℕ, Complex.log (1 + q ^ (2 * k + 1))) := by
  refine (hasProd_one_add_pow_two_mul_add_one hq).unique
    (hasProd_of_hasSum_log (fun k ↦ add_ne_zero_of_norm_lt ?_)
      (summable_log_one_add_pow_two_mul_add_one hq).hasSum)
  rw [norm_one]
  exact norm_pow_lt_one hq (Nat.succ_ne_zero _)

/-! ### Minor-arc bounds -/

/-- **Comparison of `S(q) = P(q) P(q⁴) / P(q²)²` with its values on the real axis**:
`‖S(q)‖ ≤ S(‖q‖) exp ((Re (q / (1 - q²)) - ‖q‖ / (1 - ‖q‖²)) / 6)`. Outside the open unit disc
both sides are `0`. -/
theorem norm_selfConjugates_genFun_le_mul_exp {q : ℂ} :
    ‖partitionGenFun q * partitionGenFun (q ^ 4) / partitionGenFun (q ^ 2) ^ 2‖ ≤
      ‖partitionGenFun (‖q‖ : ℂ) * partitionGenFun ((‖q‖ : ℂ) ^ 4) /
          partitionGenFun ((‖q‖ : ℂ) ^ 2) ^ 2‖ *
        Real.exp (((q / (1 - q ^ 2)).re - ‖q‖ / (1 - ‖q‖ ^ 2)) / 6) := by
  rcases le_or_gt 1 ‖q‖ with hq | hq
  · rw [partitionGenFun_eq_zero_of_one_le_norm hq, zero_mul, zero_div, norm_zero]
    positivity
  have hq' : ‖(‖q‖ : ℂ)‖ < 1 := by rwa [norm_real, norm_norm]
  rw [selfConjugates_genFun_eq_exp_tsum hq, selfConjugates_genFun_eq_exp_tsum hq', norm_exp,
    norm_exp, ← Real.exp_add, Real.exp_le_exp]
  -- The real parts of the logarithms are compared factor by factor.
  have hx : ((‖q‖ : ℂ) / (1 - (‖q‖ : ℂ) ^ 2)).re = ‖q‖ / (1 - ‖q‖ ^ 2) := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re]
  rw [← hx]
  refine hasSum_le (fun k ↦ ?_) (hasSum_re (summable_log_one_add_pow_two_mul_add_one hq).hasSum)
    ((hasSum_re (summable_log_one_add_pow_two_mul_add_one hq').hasSum).add
      (((hasSum_re (hasSum_pow_two_mul_add_one hq)).sub
        (hasSum_re (hasSum_pow_two_mul_add_one hq'))).div_const 6))
  have hw : ‖q ^ (2 * k + 1)‖ < 1 := norm_pow_lt_one hq (Nat.succ_ne_zero _)
  have hpos : 0 < ‖1 + q ^ (2 * k + 1)‖ :=
    norm_pos_iff.2 (add_ne_zero_of_norm_lt (by rwa [norm_one]))
  have hb := norm_one_add_le_mul_exp hw.le
  have hre : (q ^ (2 * k + 1)).re - ‖q ^ (2 * k + 1)‖ ≤ 0 := sub_nonpos.2 (re_le_norm _)
  have hc : ((1 : ℂ) + (‖q‖ : ℂ) ^ (2 * k + 1)) = ((1 + ‖q‖ ^ (2 * k + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [log_re, log_re, hc, norm_real, Real.norm_of_nonneg (by positivity), ← ofReal_pow,
    ofReal_re, ← norm_pow]
  calc Real.log ‖1 + q ^ (2 * k + 1)‖
      ≤ Real.log ((1 + ‖q ^ (2 * k + 1)‖) *
          Real.exp (((q ^ (2 * k + 1)).re - ‖q ^ (2 * k + 1)‖) / 6)) := by
        refine Real.log_le_log hpos (hb.trans ?_)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = _ := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

/-- **Explicit minor-arc bound for self-conjugate partitions**:
`‖P(q) P(q⁴) / P(q²)²‖ ≤ ‖P(e^{-t}) P(e^{-4t}) / P(e^{-2t})²‖ exp (1 - 1 / (132t))` at
`q = e^{-(t + iθ)}` with `t ≤ |θ| ≤ π`. For `t ≤ 0` both sides are `0`. -/
theorem norm_selfConjugates_genFun_exp_neg_le_of_le_abs {t θ : ℝ} (hθ1 : t ≤ |θ|)
    (hθ2 : |θ| ≤ π) :
    ‖partitionGenFun (cexp (-(t + θ * I))) * partitionGenFun (cexp (-(t + θ * I)) ^ 4) /
        partitionGenFun (cexp (-(t + θ * I)) ^ 2) ^ 2‖ ≤
      ‖partitionGenFun (Real.exp (-t)) * partitionGenFun ((Real.exp (-t) : ℂ) ^ 4) /
          partitionGenFun ((Real.exp (-t) : ℂ) ^ 2) ^ 2‖ *
        Real.exp (1 - 1 / (132 * t)) := by
  have hq : ‖cexp (-(t + θ * I))‖ = Real.exp (-t) := by simp [norm_exp]
  -- If the exponent on the right is nonnegative, then `‖S(q)‖ ≤ ‖S(‖q‖)‖` is enough.
  rcases le_or_gt (1 / (132 * t)) 1 with h | h
  · refine (norm_selfConjugates_genFun_le _).trans ?_
    rw [hq]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sub_nonneg.2 h))
  rw [one_div, one_lt_inv_iff₀] at h
  have ht0 : 0 < t := by linarith [h.1]
  refine norm_selfConjugates_genFun_le_mul_exp.trans ?_
  rw [hq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have hA := re_exp_div_one_sub_exp_sq_le ht0 (by linarith [h.2]) hθ1 hθ2
  have hB := one_div_sub_one_div_two_le_exp_neg_div_one_sub_exp_neg_sq t
  have : (5 / (11 * t) - (1 / t - 1) / 2) / 6 = 1 / 12 - 1 / (132 * t) := by
    field_simp
    ring
  linarith

end TauCeti
