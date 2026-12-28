/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Recurrences

/-!
# The regularized incomplete beta function for a large first parameter

For fixed `b > 0` and `0 < x < 1`, the regularized incomplete beta function has the expansion
`I_x(a, b) ∼ Γ(a + b) x ^ a (1 - x) ^ (b - 1) ∑ₖ (x / (1 - x)) ^ k / (Γ(a + k + 1) Γ(b - k))`
as `a → +∞` ([DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1)). This file proves it with an explicit
bound for the remainder, valid for every `a > 0`.

The expansion is the iterated recurrence `a B_x(a, b) = x ^ a (1 - x) ^ (b - 1) +
(b - 1) B_x(a + 1, b - 1)` of `TauCeti.incompleteBeta`, which holds for every real `b` when
`x < 1`. Dividing by `Γ(a) Γ(b)` absorbs the factors `a` and `b - 1` into reciprocal Gamma
functions, so that the remainder after `n` terms is exactly
`B_x(a + n, b - n) / (Γ(a + n) Γ(b - n))`. Here `1 / Γ` is the entire reciprocal: it vanishes at the
nonpositive integers, and so the expansion terminates when `b` is a positive integer. In Lean this
is the value `(Real.Gamma s)⁻¹ = 0` at the poles of the Gamma function.

## Main results

* `TauCeti.abs_incompleteBeta_le`: `|B_x(a, b)| ≤ max 1 ((1 - x) ^ (b - 1)) * (x ^ a / a)`;
* `TauCeti.inv_Gamma_mul_inv_Gamma_mul_incompleteBeta_eq_sum_add`: the iterated recurrence, for
  every real `b`;
* `TauCeti.regularizedIncompleteBeta_eq_mul_sum_add`: the expansion of `I_x(a, b)` with its exact
  remainder;
* `TauCeti.regularizedIncompleteBeta_natCast_right_eq_mul_sum`: the terminating case of a natural
  number `b`;
* `TauCeti.abs_regularizedIncompleteBeta_div_sub_sum_le`: the explicit bound for the remainder;
* `TauCeti.abs_regularizedIncompleteBeta_div_sub_sum_le_of_le`: for `b ≤ n + 1` the remainder after
  `n` terms is at most the absolute value of the first omitted term;
* `TauCeti.regularizedIncompleteBeta_large_a_isBigO`: DLMF 8.18.1, as the boundedness of the
  normalized remainder;
* `TauCeti.hasAsymptoticExpansion_regularizedIncompleteBeta`: DLMF 8.18.1, as an asymptotic
  expansion in the scale `1 / Γ(a + n + 1)` of
  `Asymptotics.isAsymptoticScale_inv_Gamma_add_natCast_add_one`.

## References

* [NIST Digital Library of Mathematical Functions, §8.18(i)](https://dlmf.nist.gov/8.18.i).
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.3.3, p. 291.
-/

public section

open Asymptotics Filter Finset

namespace TauCeti

variable {a b x : ℝ}

/-- An elementary bound for the incomplete beta function: on `[0, x]` the factor
`(1 - t) ^ (b - 1)` is at most the larger of its two end values, and `∫ t in 0..x, t ^ (a - 1)` is
`x ^ a / a`. The parameter `b` may be any real number. -/
theorem abs_incompleteBeta_le (ha : 0 ≤ a) (b : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    |incompleteBeta a b x| ≤ max 1 ((1 - x) ^ (b - 1)) * (x ^ a / a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rw [← incompleteBeta_one_right ha.le, incompleteBeta_def, incompleteBeta_def,
    ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hx0 (.of_forall fun t ht => ?_) ?_
  · have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1x : 0 < 1 - x := by linarith
    rw [sub_self, Real.rpow_zero, mul_one, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht1.le _), mul_comm]
    gcongr
    · exact Real.rpow_nonneg ht.1.le _
    rcases le_total 0 (b - 1) with hb | hb
    · exact (Real.rpow_le_one ht1.le (by linarith [ht.1]) hb).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos h1x (by linarith [ht.2]) hb).trans (le_max_right _ _)
  · simpa using (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).const_mul
      (max 1 ((1 - x) ^ (b - 1)))

/-- One step of `inv_Gamma_mul_inv_Gamma_mul_incompleteBeta_eq_sum_add`: the recurrence of the
incomplete beta function divided by `Γ(a + 1) Γ(b)`. -/
private theorem inv_Gamma_mul_inv_Gamma_mul_incompleteBeta_eq_add (ha : 0 < a) (b : ℝ)
    (hx : x < 1) :
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹ * incompleteBeta a b x =
      x ^ a * (1 - x) ^ (b - 1) * ((Real.Gamma (a + 1))⁻¹ * (Real.Gamma b)⁻¹) +
        (Real.Gamma (a + 1))⁻¹ * (Real.Gamma (b - 1))⁻¹ * incompleteBeta (a + 1) (b - 1) x := by
  have hb : (Real.Gamma (b - 1))⁻¹ = (b - 1) * (Real.Gamma b)⁻¹ := by
    simpa using Real.inv_Gamma_sub_natCast b 1
  have h := mul_incompleteBeta_eq_add_mul_add_one_left_sub_one_right ha b hx
  rw [hb, Real.Gamma_add_one ha.ne', mul_inv]
  field_simp
  linear_combination (Real.Gamma b)⁻¹ * h

/-- **The iterated recurrence of the incomplete beta function**: for `a > 0`, `x < 1` and every
real `b`, `B_x(a, b) / (Γ(a) Γ(b))` is the sum of the first `n` terms
`x ^ (a + k) (1 - x) ^ (b - k - 1) / (Γ(a + k + 1) Γ(b - k))` and the remainder
`B_x(a + n, b - n) / (Γ(a + n) Γ(b - n))`. -/
theorem inv_Gamma_mul_inv_Gamma_mul_incompleteBeta_eq_sum_add (ha : 0 < a) (b : ℝ) (hx : x < 1)
    (n : ℕ) :
    (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹ * incompleteBeta a b x =
      ∑ k ∈ range n, x ^ (a + k) * (1 - x) ^ (b - k - 1) *
          ((Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹) +
        (Real.Gamma (a + n))⁻¹ * (Real.Gamma (b - n))⁻¹ * incompleteBeta (a + n) (b - n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, inv_Gamma_mul_inv_Gamma_mul_incompleteBeta_eq_add (by positivity) _ hx,
      sum_range_succ, Nat.cast_succ, ← add_assoc a, ← sub_sub b]
    ring

/-- **The expansion of the regularized incomplete beta function with its exact remainder**: for
`a, b > 0`, `0 ≤ x < 1` and every `n`,
`I_x(a, b) = Γ(a + b) x ^ a (1 - x) ^ (b - 1) ∑_{k < n} (x / (1 - x)) ^ k / (Γ(a + k + 1) Γ(b - k))
+ Γ(a + b) B_x(a + n, b - n) / (Γ(a + n) Γ(b - n))`. -/
theorem regularizedIncompleteBeta_eq_mul_sum_add (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x)
    (hx1 : x < 1) (n : ℕ) :
    regularizedIncompleteBeta a b x =
      Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1) *
          ∑ k ∈ range n, (x / (1 - x)) ^ k * (Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹ +
        Real.Gamma (a + b) *
          ((Real.Gamma (a + n))⁻¹ * (Real.Gamma (b - n))⁻¹ *
            incompleteBeta (a + n) (b - n) x) := by
  have h1x : 0 < 1 - x := by linarith
  have h := inv_Gamma_mul_inv_Gamma_mul_incompleteBeta_eq_sum_add ha b hx1 n
  rw [regularizedIncompleteBeta_eq_incompleteBeta_div_of_mem_Icc ha hb ⟨hx0, hx1.le⟩,
    ProbabilityTheory.beta, div_div_eq_mul_div, div_eq_mul_inv, mul_inv]
  have hsum : ∑ k ∈ range n, x ^ (a + k) * (1 - x) ^ (b - k - 1) *
        ((Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹) =
      x ^ a * (1 - x) ^ (b - 1) *
        ∑ k ∈ range n, (x / (1 - x)) ^ k * (Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹ := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.rpow_add_natCast' hx0 (by positivity), sub_right_comm, Real.rpow_sub_natCast h1x.ne',
      div_pow]
    ring
  rw [hsum] at h
  linear_combination Real.Gamma (a + b) * h

/-- **The terminating expansion**: for a natural number `b` the terms with `k ≥ b` vanish, and for
`a > 0`, `0 ≤ x < 1` and `n ≥ b` the first `n` terms of
[DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1) sum exactly to `I_x(a, b)`. At `b = 0` both sides are
`0`. -/
theorem regularizedIncompleteBeta_natCast_right_eq_mul_sum (ha : 0 < a) (hx0 : 0 ≤ x)
    (hx1 : x < 1) {b n : ℕ} (hbn : b ≤ n) :
    regularizedIncompleteBeta a b x =
      Real.Gamma (a + b) * x ^ a * (1 - x) ^ ((b : ℝ) - 1) *
        ∑ k ∈ range n, (x / (1 - x)) ^ k * (Real.Gamma (a + k + 1))⁻¹ *
          (Real.Gamma (b - k))⁻¹ := by
  have hG {k : ℕ} (hk : b ≤ k) : Real.Gamma ((b : ℝ) - k) = 0 := by
    rw [← neg_sub, ← Nat.cast_sub hk, Real.Gamma_neg_nat_eq_zero]
  rcases b.eq_zero_or_pos with rfl | hb
  · rw [sum_eq_zero fun k _ => by rw [hG k.zero_le, inv_zero, mul_zero]]
    simp
  · rw [regularizedIncompleteBeta_eq_mul_sum_add ha (by positivity) hx0 hx1 n, hG hbn]
    simp

/-- The normalized remainder of [DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1) after `n` terms, in
terms of `B_x(a + n, b - n)`. -/
private theorem regularizedIncompleteBeta_div_sub_sum_eq (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x)
    (hx1 : x < 1) (n : ℕ) :
    regularizedIncompleteBeta a b x / (Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1)) -
        ∑ k ∈ range n, (x / (1 - x)) ^ k * (Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹ =
      (Real.Gamma (a + n))⁻¹ * (Real.Gamma (b - n))⁻¹ * incompleteBeta (a + n) (b - n) x /
        (x ^ a * (1 - x) ^ (b - 1)) := by
  have hG := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hxa := (Real.rpow_pos_of_pos hx0 a).ne'
  have hxb := (Real.rpow_pos_of_pos (sub_pos.2 hx1) (b - 1)).ne'
  rw [regularizedIncompleteBeta_eq_mul_sum_add ha hb hx0.le hx1 n]
  field_simp
  ring

/-- **An explicit remainder bound for [DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1)**: for `b > 0`,
`0 < x < 1` and every `n`, the normalized remainder after `n` terms is at most a constant
independent of `a` times `1 / Γ(a + n + 1)`, for every `a > 0`. -/
theorem abs_regularizedIncompleteBeta_div_sub_sum_le (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x)
    (hx1 : x < 1) (n : ℕ) :
    |regularizedIncompleteBeta a b x / (Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1)) -
        ∑ k ∈ range n, (x / (1 - x)) ^ k * (Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹| ≤
      max (x ^ n * (1 - x) ^ (1 - b)) ((x / (1 - x)) ^ n) * |(Real.Gamma (b - n))⁻¹| *
        (Real.Gamma (a + n + 1))⁻¹ := by
  have h1x : 0 < 1 - x := by linarith
  have han : 0 < a + n := by positivity
  have hG := Real.Gamma_pos_of_pos han
  have hxa := Real.rpow_pos_of_pos hx0 a
  have hxb := Real.rpow_pos_of_pos h1x (b - 1)
  have hmax : max (x ^ n * (1 - x) ^ (1 - b)) ((x / (1 - x)) ^ n) =
      max 1 ((1 - x) ^ (b - n - 1)) * (x ^ n / (1 - x) ^ (b - 1)) := by
    rw [max_mul_of_nonneg _ _ (by positivity), sub_right_comm, Real.rpow_sub_natCast h1x.ne',
      ← neg_sub b 1, Real.rpow_neg h1x.le, div_pow]
    congr 1 <;> field_simp
  rw [regularizedIncompleteBeta_div_sub_sum_eq ha hb hx0 hx1, hmax, Real.Gamma_add_one han.ne',
    abs_div, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hG), abs_of_pos (mul_pos hxa hxb)]
  calc (Real.Gamma (a + n))⁻¹ * |(Real.Gamma (b - n))⁻¹| * |incompleteBeta (a + n) (b - n) x| /
        (x ^ a * (1 - x) ^ (b - 1))
      ≤ (Real.Gamma (a + n))⁻¹ * |(Real.Gamma (b - n))⁻¹| *
          (max 1 ((1 - x) ^ (b - n - 1)) * (x ^ (a + n) / (a + n))) /
            (x ^ a * (1 - x) ^ (b - 1)) := by
        gcongr
        exact abs_incompleteBeta_le han.le _ hx0.le hx1
    _ = _ := by
        rw [Real.rpow_add_natCast hx0.ne']
        field_simp

/-- **The remainder of [DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1) is at most the first omitted
term**: for `a, b > 0`, `0 < x < 1` and `n ≥ b - 1`, the normalized remainder after `n` terms is at
most `(x / (1 - x)) ^ n / (Γ(a + n + 1) |Γ(b - n)|)`. -/
theorem abs_regularizedIncompleteBeta_div_sub_sum_le_of_le (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x)
    (hx1 : x < 1) {n : ℕ} (hbn : b ≤ n + 1) :
    |regularizedIncompleteBeta a b x / (Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1)) -
        ∑ k ∈ range n, (x / (1 - x)) ^ k * (Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹| ≤
      (x / (1 - x)) ^ n * (Real.Gamma (a + n + 1))⁻¹ * |(Real.Gamma (b - n))⁻¹| := by
  have h1x : 0 < 1 - x := by linarith
  have hle : x ^ n * (1 - x) ^ (1 - b) ≤ (x / (1 - x)) ^ n := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (1 - x), ← Real.rpow_neg h1x.le]
    gcongr ?_ * ?_
    exact Real.rpow_le_rpow_of_exponent_ge h1x (by linarith) (by linarith)
  refine (abs_regularizedIncompleteBeta_div_sub_sum_le ha hb hx0 hx1 n).trans_eq ?_
  rw [max_eq_right hle, mul_right_comm]

/-- **The regularized incomplete beta function for a large first parameter**
([DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1)): for fixed `b > 0` and `0 < x < 1`,
`I_x(a, b) = Γ(a + b) x ^ a (1 - x) ^ (b - 1) (∑_{k < n} (x / (1 - x)) ^ k / (Γ(a + k + 1) Γ(b - k))
+ O(1 / Γ(a + n + 1)))` as `a → +∞`, as an asymptotic expansion in the scale `1 / Γ(a + n + 1)` of
`Asymptotics.isAsymptoticScale_inv_Gamma_add_natCast_add_one`. -/
theorem hasAsymptoticExpansion_regularizedIncompleteBeta (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1) :
    HasAsymptoticExpansion atTop (fun (n : ℕ) (a : ℝ) => (Real.Gamma (a + n + 1))⁻¹)
      (fun n => (x / (1 - x)) ^ n * (Real.Gamma (b - n))⁻¹)
      fun a => regularizedIncompleteBeta a b x /
        (Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1)) := by
  refine .of_isBigO fun n => IsBigO.of_bound
    (max (x ^ n * (1 - x) ^ (1 - b)) ((x / (1 - x)) ^ n) * |(Real.Gamma (b - n))⁻¹|) ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hG := Real.Gamma_pos_of_pos (by positivity : 0 < a + n + 1)
  simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hG), smul_eq_mul, mul_left_comm, mul_assoc]
    using abs_regularizedIncompleteBeta_div_sub_sum_le ha hb hx0 hx1 n

/-- **[DLMF 8.18.1](https://dlmf.nist.gov/8.18.E1) as a bounded normalized remainder**: for fixed
`b > 0`, `0 < x < 1` and `n`, the remainder after `n` terms multiplied by `Γ(a + n + 1)` is bounded
as `a → +∞`. -/
theorem regularizedIncompleteBeta_large_a_isBigO (hb : 0 < b) (hx0 : 0 < x) (hx1 : x < 1)
    (n : ℕ) :
    (fun a : ℝ => Real.Gamma (a + n + 1) *
      (regularizedIncompleteBeta a b x / (Real.Gamma (a + b) * x ^ a * (1 - x) ^ (b - 1)) -
        ∑ k ∈ range n, (x / (1 - x)) ^ k * (Real.Gamma (a + k + 1))⁻¹ * (Real.Gamma (b - k))⁻¹))
      =O[atTop] fun _ => (1 : ℝ) := by
  refine ((isBigO_refl (fun a : ℝ => Real.Gamma (a + n + 1)) atTop).mul
    ((hasAsymptoticExpansion_regularizedIncompleteBeta hb hx0 hx1).isBigO n)).congr' ?_ ?_
  · exact .of_forall fun a => by simp only [smul_eq_mul, mul_left_comm, mul_assoc]
  · filter_upwards [eventually_gt_atTop 0] with a ha
    exact mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by positivity)).ne'

end TauCeti
