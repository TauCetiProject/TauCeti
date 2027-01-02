/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor

/-!
# Taylor remainders of the exponential on the imaginary axis

For real `x`, the Taylor polynomial of degree `n - 1` approximates `exp (x * I)` to within
`|x| ^ n / n !` (`TauCeti.norm_exp_ofReal_mul_I_sub_sum_le`), by the Taylor bound on the closed
left half-plane. The first-order remainder is at most `x ^ 2 / 2`
(`TauCeti.norm_exp_ofReal_mul_I_sub_one_sub_le`). The two cases used to estimate a characteristic
function near the origin are spelled out for the second-order remainder: it is at most `|x| ^ 3 / 6`
(`TauCeti.norm_exp_ofReal_mul_I_sub_le_cube`) and at most `x ^ 2`
(`TauCeti.norm_exp_ofReal_mul_I_sub_le_sq`). The first is sharp as `x → 0`. The second has the
right order of growth for large `|x|`, where the remainder is asymptotic to `x ^ 2 / 2`. In
particular `(exp (t x I) - 1 - t x I) / x ^ 2 → -t ^ 2 / 2` as `x → 0`
(`TauCeti.tendsto_exp_mul_I_sub_one_sub_div_sq`). The remainder of order zero
satisfies `‖exp (x * I) - 1‖ ≤ 2 * |x| ^ p` for every exponent `0 ≤ p ≤ 1`
(`Real.norm_exp_ofReal_mul_I_sub_one_le_rpow`), so `1 - cos x ≤ 2 * |x| ^ p` for every exponent
`0 ≤ p ≤ 2` (`Real.one_sub_cos_le_two_mul_abs_rpow`).

For `|x| ≤ 1`, `exp (x * I)` also factors as `(1 + x * I) * exp (-x ^ 2 / 2)` up to `|x| ^ 3`
(`TauCeti.norm_exp_ofReal_mul_I_sub_one_add_mul_exp_le`), and that product has norm at most `1`
(`TauCeti.norm_one_add_ofReal_mul_I_mul_exp_le_one`). Multiplying over the terms of a finite sum
with `|xⱼ| ≤ B ≤ 1` gives `exp (I * ∑ⱼ xⱼ) ≈ ∏ⱼ (1 + xⱼ * I) * exp (-∑ⱼ xⱼ ^ 2 / 2)` with error at
most `B * ∑ⱼ xⱼ ^ 2` (`TauCeti.norm_exp_ofReal_sum_mul_I_sub_prod_mul_exp_le`), and
`‖∏ⱼ (1 + xⱼ * I)‖ ^ 2 = ∏ⱼ (1 + xⱼ ^ 2)` (`TauCeti.sq_norm_prod_one_add_ofReal_mul_I`, from
`‖1 + x * I‖ ^ 2 = 1 + x ^ 2`, `TauCeti.sq_norm_one_add_ofReal_mul_I`). This is McLeish's product
expansion of a characteristic function, in which `∏ⱼ (1 + xⱼ * I)` is a martingale when the `xⱼ`
are martingale differences.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 26, (26.4).
* D. L. McLeish, *Dependent central limit theorems and invariance principles*, Ann. Probab. 2
  (1974), 620–628.
-/

public section

open Complex Finset Nat

namespace TauCeti

/-- **Taylor bound for `exp (x * I)`.** For every real `x` and every `n`, the Taylor polynomial
of degree `n - 1` approximates `exp (x * I)` to within `|x| ^ n / n !`. -/
theorem norm_exp_ofReal_mul_I_sub_sum_le (n : ℕ) (x : ℝ) :
    ‖exp (x * I) - ∑ k ∈ range n, ((x : ℂ) * I) ^ k / (k ! : ℂ)‖ ≤ |x| ^ n / (n ! : ℝ) := by
  simpa only [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one] using
    (((x : ℂ) * I).norm_exp_sub_sum_range_le_of_re_nonpos n (by simp))

/-- The first-order Taylor remainder of `x ↦ exp (x * I)` is at most `x ^ 2 / 2`. -/
theorem norm_exp_ofReal_mul_I_sub_one_sub_le (x : ℝ) :
    ‖exp (x * I) - 1 - x * I‖ ≤ x ^ 2 / 2 := by
  simpa [sum_range_succ, Nat.factorial, sub_sub] using norm_exp_ofReal_mul_I_sub_sum_le 2 x

/-- The second-order Taylor remainder of `x ↦ exp (x * I)` is at most `|x| ^ 3 / 6`. -/
theorem norm_exp_ofReal_mul_I_sub_le_cube (x : ℝ) :
    ‖exp (x * I) - (1 + x * I - x ^ 2 / 2)‖ ≤ |x| ^ 3 / 6 := by
  have h := norm_exp_ofReal_mul_I_sub_sum_le 3 x
  have hs : ∑ k ∈ range 3, ((x : ℂ) * I) ^ k / (k ! : ℂ) = 1 + x * I - x ^ 2 / 2 := by
    simp only [sum_range_succ, range_zero, sum_empty]
    simp [Nat.factorial, mul_pow, I_sq]
    ring
  rw [hs] at h
  simpa [Nat.factorial] using h

/-- **The Hölder bound for `exp (x * I)` at `0`.** For every real `x` and every exponent
`0 ≤ p ≤ 1`, `‖exp (x * I) - 1‖ ≤ 2 * |x| ^ p`. -/
theorem _root_.Real.norm_exp_ofReal_mul_I_sub_one_le_rpow (x : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ‖exp (x * I) - 1‖ ≤ 2 * |x| ^ p := by
  have h0 : 0 ≤ min |x| 1 := le_min (abs_nonneg x) zero_le_one
  rw [mul_comm (x : ℂ)]
  refine (norm_exp_I_mul_ofReal_sub_one_le_two_mul_min x).trans ?_
  gcongr
  exact (Real.self_le_rpow_of_le_one h0 (min_le_right _ _) hp1).trans
    (Real.rpow_le_rpow h0 (min_le_left _ _) hp0)

/-- For every real `x` and every exponent `0 ≤ p ≤ 2`, `1 - cos x ≤ 2 * |x| ^ p`. -/
theorem _root_.Real.one_sub_cos_le_two_mul_abs_rpow (x : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    1 - Real.cos x ≤ 2 * |x| ^ p := by
  have h : ‖exp (x * I) - 1‖ ^ 2 = 2 * (1 - Real.cos x) := by
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      one_re, one_im]
    linear_combination Real.sin_sq_add_cos_sq x
  have hle := pow_le_pow_left₀ (norm_nonneg _)
    (x.norm_exp_ofReal_mul_I_sub_one_le_rpow (p := p / 2) (by linarith) (by linarith)) 2
  rw [h, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg x), Nat.cast_ofNat,
    div_mul_cancel₀ p two_ne_zero] at hle
  linarith

/-- The second-order Taylor remainder of `x ↦ exp (x * I)` is at most `x ^ 2`. -/
theorem norm_exp_ofReal_mul_I_sub_le_sq (x : ℝ) :
    ‖exp (x * I) - (1 + x * I - x ^ 2 / 2)‖ ≤ x ^ 2 := by
  have h := norm_exp_ofReal_mul_I_sub_sum_le 2 x
  have hs : exp (x * I) - (1 + x * I - x ^ 2 / 2) =
      (exp (x * I) - ∑ k ∈ range 2, ((x : ℂ) * I) ^ k / (k ! : ℂ)) + (x : ℂ) ^ 2 / 2 := by
    simp only [sum_range_succ, range_zero, sum_empty]
    simp
    ring
  have h2 : ‖(x : ℂ) ^ 2 / 2‖ = x ^ 2 / 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp
  rw [hs]
  refine (norm_add_le _ _).trans ?_
  rw [h2]
  have : |x| ^ 2 / (2 ! : ℝ) = x ^ 2 / 2 := by simp [sq_abs, Nat.factorial]
  linarith

/-- Near the origin, `exp (t x I) - 1 - t x I` is asymptotic to `-t ^ 2 x ^ 2 / 2`: divided by
`x ^ 2`, it tends to `-t ^ 2 / 2`. -/
theorem tendsto_exp_mul_I_sub_one_sub_div_sq (t : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (exp (t * x * I) - 1 - t * x * I) / (x ^ 2 : ℝ))
      (nhdsWithin 0 {0}ᶜ) (nhds (-(t ^ 2 : ℝ) / 2 : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (((continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds (f := fun x : ℝ ↦ |t| ^ 3 / 6 * |x|))
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hb := norm_exp_ofReal_mul_I_sub_le_cube (t * x)
  have heq : (exp (t * x * I) - 1 - t * x * I) / (x ^ 2 : ℝ) - (-(t ^ 2 : ℝ) / 2 : ℂ) =
      (exp ((t * x : ℝ) * I) - (1 + (t * x : ℝ) * I - ((t * x : ℝ) : ℂ) ^ 2 / 2)) /
        (x ^ 2 : ℝ) := by
    push_cast
    field_simp
    ring
  rw [heq, norm_div, norm_real, Real.norm_of_nonneg (sq_nonneg x),
    div_le_iff₀ (pow_pos (abs_pos.2 hx) 2 |>.trans_eq (sq_abs x))]
  calc _ ≤ |t * x| ^ 3 / 6 := hb
    _ = |t| ^ 3 / 6 * |x| * x ^ 2 := by rw [abs_mul, ← sq_abs x]; ring

/-- The squared norm of `1 + x * I`, for real `x`, is `1 + x ^ 2`. -/
theorem sq_norm_one_add_ofReal_mul_I (x : ℝ) : ‖1 + x * I‖ ^ 2 = 1 + x ^ 2 := by
  rw [← ofReal_one, norm_add_mul_I, Real.sq_sqrt (by positivity), one_pow]

/-- The factor `(1 + x * I) * exp (-x ^ 2 / 2)` has norm at most `1`, since
`(1 + x ^ 2) * exp (-x ^ 2) ≤ 1`. -/
theorem norm_one_add_ofReal_mul_I_mul_exp_le_one (x : ℝ) :
    ‖(1 + x * I) * Real.exp (-(x ^ 2 / 2))‖ ≤ 1 := by
  have h2 : Real.exp (-(x ^ 2 / 2)) ^ 2 * Real.exp (x ^ 2) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_mul, mul_pow, sq_norm_one_add_ofReal_mul_I, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h3 := Real.add_one_le_exp (x ^ 2)
  nlinarith [Real.exp_pos (-(x ^ 2 / 2)), sq_nonneg (Real.exp (-(x ^ 2 / 2)))]

/-- **The product factorization of `exp (x * I)`.** For real `x` with `|x| ≤ 1`, `exp (x * I)`
agrees with `(1 + x * I) * exp (-x ^ 2 / 2)` up to `|x| ^ 3`. Multiplying these factorizations
over the summands of a sum `∑ⱼ xⱼ` writes `exp (I * ∑ⱼ xⱼ)` as the product `∏ⱼ (1 + xⱼ * I)`
times `exp (-∑ⱼ xⱼ ^ 2 / 2)`, up to `∑ⱼ |xⱼ| ^ 3`. -/
theorem norm_exp_ofReal_mul_I_sub_one_add_mul_exp_le {x : ℝ} (hx : |x| ≤ 1) :
    ‖exp (x * I) - (1 + x * I) * Real.exp (-(x ^ 2 / 2))‖ ≤ |x| ^ 3 := by
  set e := Real.exp (-(x ^ 2 / 2))
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h1 : |e - 1 + x ^ 2 / 2| ≤ (x ^ 2 / 2) ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -(x ^ 2 / 2)) (by
      rw [abs_neg, abs_of_nonneg (by positivity), hx2]
      nlinarith [abs_nonneg x])
    simpa only [sub_neg_eq_add, neg_sq] using h
  have h2 : |e - 1| ≤ x ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by
      simp only [Left.neg_nonpos_iff]; positivity)))]
    linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]
  have hsplit : exp (x * I) - (1 + x * I) * e = (exp (x * I) - (1 + x * I - x ^ 2 / 2)) -
      (((e - 1 + x ^ 2 / 2 : ℝ) : ℂ) + x * I * ((e - 1 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hsplit]
  calc _ ≤ ‖exp (x * I) - (1 + x * I - x ^ 2 / 2)‖ +
        (‖((e - 1 + x ^ 2 / 2 : ℝ) : ℂ)‖ + ‖(x : ℂ) * I * ((e - 1 : ℝ) : ℂ)‖) :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ |x| ^ 3 / 6 + ((x ^ 2 / 2) ^ 2 + |x| * (x ^ 2 / 2)) := by
        simp only [norm_real, norm_mul, norm_I, mul_one, Real.norm_eq_abs]
        gcongr
        exact norm_exp_ofReal_mul_I_sub_le_cube x
    _ ≤ |x| ^ 3 := by
        have h4 : |x| * |x| ^ 3 ≤ |x| ^ 3 :=
          mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) 3) hx
        rw [hx2]
        nlinarith [h4]

/-- The norm of a product of factors `1 + x * I` with real `x`: its square is
`∏ j ∈ s, (1 + x j ^ 2)`. -/
theorem sq_norm_prod_one_add_ofReal_mul_I {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ‖∏ j ∈ s, (1 + (x j : ℂ) * I)‖ ^ 2 = ∏ j ∈ s, (1 + x j ^ 2) := by
  rw [norm_prod, ← prod_pow]
  exact prod_congr rfl fun j _ ↦ sq_norm_one_add_ofReal_mul_I (x j)

/-- **The product factorization of `exp (I * ∑ⱼ xⱼ)`.** If the real numbers `x j`, `j ∈ s`, satisfy
`|x j| ≤ B ≤ 1`, then `exp (I * ∑ⱼ xⱼ)` agrees with `∏ⱼ (1 + xⱼ * I) * exp (-∑ⱼ xⱼ ^ 2 / 2)` up to
`B * ∑ⱼ xⱼ ^ 2`. -/
theorem norm_exp_ofReal_sum_mul_I_sub_prod_mul_exp_le {ι : Type*} (s : Finset ι) {x : ι → ℝ} {B : ℝ}
    (hB : ∀ j ∈ s, |x j| ≤ B) (hB1 : B ≤ 1) :
    ‖exp ((∑ j ∈ s, x j : ℝ) * I) -
        (∏ j ∈ s, (1 + (x j : ℂ) * I)) * Real.exp (-((∑ j ∈ s, x j ^ 2) / 2))‖ ≤
      B * ∑ j ∈ s, x j ^ 2 := by
  have h1 : exp ((∑ j ∈ s, x j : ℝ) * I) = ∏ j ∈ s, exp (x j * I) := by
    rw [ofReal_sum, sum_mul, exp_sum]
  have h2 : (∏ j ∈ s, (1 + (x j : ℂ) * I)) * Real.exp (-((∑ j ∈ s, x j ^ 2) / 2)) =
      ∏ j ∈ s, (1 + (x j : ℂ) * I) * Real.exp (-(x j ^ 2 / 2)) := by
    simp only [prod_mul_distrib, ← ofReal_prod, ← Real.exp_sum, div_eq_mul_inv, sum_mul,
      sum_neg_distrib]
  rw [h1, h2]
  refine (norm_prod_sub_prod_le_sum_norm_sub s (fun j _ ↦ (norm_exp_ofReal_mul_I _).le)
    fun j _ ↦ norm_one_add_ofReal_mul_I_mul_exp_le_one _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦
    (norm_exp_ofReal_mul_I_sub_one_add_mul_exp_le ((hB j hj).trans hB1)).trans ?_
  rw [_root_.pow_succ, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB j hj) (sq_nonneg _)

end TauCeti
