/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Taylor remainders of the exponential on the imaginary axis

For real `x`, the Taylor polynomial of degree `n - 1` approximates `exp (x * I)` to within
`|x| ^ n / n !` (`TauCeti.norm_exp_ofReal_mul_I_sub_sum_le`). Unlike the bounds for a general
complex argument, which need `‖x‖ ≤ 1`, this holds for every real `x`, because `exp (x * I)` stays
on the unit circle. The two cases used to estimate a characteristic function near the origin are
spelled out for the second-order remainder: it is at most `|x| ^ 3 / 6`
(`TauCeti.norm_exp_ofReal_mul_I_sub_le_cube`) and at most `x ^ 2`
(`TauCeti.norm_exp_ofReal_mul_I_sub_le_sq`). The first is sharp as `x → 0`. The second has the
right order of growth for large `|x|`, where the remainder is asymptotic to `x ^ 2 / 2`.

For `|x| ≤ 1`, `exp (x * I)` also factors as `(1 + x * I) * exp (-x ^ 2 / 2)` up to `|x| ^ 3`
(`TauCeti.norm_exp_ofReal_mul_I_sub_one_add_mul_exp_le`), and that product has norm at most `1`
(`TauCeti.norm_one_add_ofReal_mul_I_mul_exp_le_one`). Multiplying over the terms of a finite sum
with `|xⱼ| ≤ B ≤ 1` gives `exp (I * ∑ⱼ xⱼ) ≈ ∏ⱼ (1 + xⱼ * I) * exp (-∑ⱼ xⱼ ^ 2 / 2)` with error at
most `B * ∑ⱼ xⱼ ^ 2` (`TauCeti.norm_exp_ofReal_sum_mul_I_sub_prod_mul_exp_le`), and
`‖∏ⱼ (1 + xⱼ * I)‖ ^ 2 = ∏ⱼ (1 + xⱼ ^ 2)` (`TauCeti.sq_norm_prod_one_add_ofReal_mul_I`, from
`‖1 + x * I‖ ^ 2 = 1 + x ^ 2`, `TauCeti.sq_norm_one_add_ofReal_mul_I`). This is McLeish's product
expansion of a characteristic function, in which `∏ⱼ (1 + xⱼ * I)` is a martingale when the `xⱼ`
are martingale differences. The `L²` bound `‖exp (x * I) - z * c‖ ^ 2 ≤ 2 + 2 * ‖z‖ ^ 2` for
`‖c‖ ≤ 1` (`TauCeti.sq_norm_exp_ofReal_mul_I_sub_mul_le`) controls the error of the expansion.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 26, (26.4).
* D. L. McLeish, *Dependent central limit theorems and invariance principles*, Ann. Probab. 2
  (1974), 620–628.
-/

public section

open Complex Finset Nat

namespace TauCeti

/-- The partial sums of the exponential series along the imaginary axis differentiate to `I`
times the previous partial sum. -/
private theorem hasDerivAt_sum_range_ofReal_mul_I_pow_div (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ k ∈ range (n + 1), ((s : ℂ) * I) ^ k / (k ! : ℂ))
      (I * ∑ k ∈ range n, ((t : ℂ) * I) ^ k / (k ! : ℂ)) t := by
  have hI : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const I
  induction n with
  | zero => simpa using hasDerivAt_const t (1 : ℂ)
  | succ n ih =>
    have hpow := (hI.pow (n + 1)).div_const ((n + 1) ! : ℂ)
    convert ih.add hpow using 1
    · ext s
      rw [sum_range_succ _ (n + 1)]
      rfl
    · rw [sum_range_succ, mul_add, Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp

/-- The Taylor remainders of `exp (x * I)` are invariant under `x ↦ -x` in norm. -/
private theorem norm_exp_ofReal_mul_I_sub_sum_neg (n : ℕ) (x : ℝ) :
    ‖exp (↑(-x) * I) - ∑ k ∈ range n, (((-x : ℝ) : ℂ) * I) ^ k / (k ! : ℂ)‖ =
      ‖exp (x * I) - ∑ k ∈ range n, ((x : ℂ) * I) ^ k / (k ! : ℂ)‖ := by
  rw [← Complex.norm_conj (exp (x * I) - _)]
  congr 1
  have hc : (starRingEnd ℂ) ((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I := by simp
  simp only [map_sub, map_sum, map_div₀, map_pow, map_natCast, ← Complex.exp_conj, hc]

/-- **Taylor bound for `exp (x * I)`.** For every real `x` and every `n`, the Taylor polynomial
of degree `n - 1` approximates `exp (x * I)` to within `|x| ^ n / n !`. -/
theorem norm_exp_ofReal_mul_I_sub_sum_le (n : ℕ) (x : ℝ) :
    ‖exp (x * I) - ∑ k ∈ range n, ((x : ℂ) * I) ^ k / (k ! : ℂ)‖ ≤ |x| ^ n / (n ! : ℝ) := by
  -- reduce to `0 ≤ x` by conjugation, then induct on `n` with the fencing theorem
  suffices h : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖exp (x * I) - ∑ k ∈ range n, ((x : ℂ) * I) ^ k / (k ! : ℂ)‖ ≤ x ^ n / (n ! : ℝ) by
    rcases le_total 0 x with hx | hx
    · simpa [abs_of_nonneg hx] using h n x hx
    · rw [abs_of_nonpos hx, ← norm_exp_ofReal_mul_I_sub_sum_neg]
      exact h n (-x) (neg_nonneg.2 hx)
  intro n
  induction n with
  | zero =>
    intro x _
    simp [Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    intro x hx
    have hderiv (t : ℝ) : HasDerivAt
        (fun s : ℝ ↦ exp (s * I) - ∑ k ∈ range (n + 1), ((s : ℂ) * I) ^ k / (k ! : ℂ))
        (I * (exp (t * I) - ∑ k ∈ range n, ((t : ℂ) * I) ^ k / (k ! : ℂ))) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ exp (s * I)) (exp (t * I) * I) t := by
        have hI : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
          simpa using ((hasDerivAt_id t).ofReal_comp).mul_const I
        exact hI.cexp
      convert hexp.sub (hasDerivAt_sum_range_ofReal_mul_I_pow_div n t) using 1
      ring
    have hB (t : ℝ) :
        HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) / ((n + 1) ! : ℝ)) (t ^ n / (n ! : ℝ)) t := by
      convert (hasDerivAt_pow (n + 1) t).div_const ((n + 1) ! : ℝ) using 1
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) ?_ hB (fun t ht ↦ ?_) ⟨hx, le_rfl⟩
    · simp [sum_range_succ']
    · rw [norm_mul, Complex.norm_I, one_mul]
      exact ih t ht.1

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

/-- For `‖c‖ ≤ 1`, the squared distance from `exp (x * I)` to `z * c` is at most
`2 + 2 * ‖z‖ ^ 2`. -/
theorem sq_norm_exp_ofReal_mul_I_sub_mul_le (x : ℝ) (z : ℂ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖exp (x * I) - z * c‖ ^ 2 ≤ 2 + 2 * ‖z‖ ^ 2 := by
  have h := (norm_sub_le (exp (x * I)) (z * c)).trans (add_le_add (norm_exp_ofReal_mul_I _).le
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)))
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖z‖ - 1)]

end TauCeti
