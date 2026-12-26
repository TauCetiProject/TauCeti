/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.PointCount
import TauCeti.Analysis.Polynomial.RealRootedTrace
import TauCeti.NumberTheory.WeilPolynomial.QuadraticFactorization

/-!
# Serre's bound for the curve counts of a symmetric Weil polynomial

Let `P` be a Weil `q`-polynomial which is `q`-symmetric of genus `g`, with virtual curve counts
`N_r = q ^ r + 1 - ∑ α ^ r`. The triangle inequality gives `|N_1 - (q + 1)| ≤ 2 g √q`, hence
`|N_1 - (q + 1)| ≤ ⌊2 g √q⌋`. Serre's bound is `|N_1 - (q + 1)| ≤ g ⌊2 √q⌋`, which is smaller in
general: for `q = 2` and `g = 3` it is `6` instead of `8`.

The sum of the roots of `P` is the sum of the `g` roots of the real Weil polynomial of `P`, an
integer polynomial whose roots are real of absolute value at most `2 √q < ⌊2 √q⌋ + 1`. So the bound
is an instance of the trace bound for real-rooted integer polynomials
(`Polynomial.Monic.neg_nextCoeff_le_natDegree_mul`). Its equality case shows that the upper and the
lower bound are attained only by `(X ^ 2 + m X + q) ^ g` and `(X ^ 2 - m X + q) ^ g`, where
`m = ⌊2 √q⌋`.

The integer `⌊2 √q⌋` is written `Nat.sqrt (4 * q)`. The results for the count `N_r` follow from the
case `r = 1`, applied to the `r`-th Weil power of `P`.

## Main results

* `TauCeti.IsWeilPolynomial.abs_nextCoeff_le`: the coefficient of `X ^ (2 g - 1)` in `P` has
  absolute value at most `g ⌊2 √q⌋`.
* `TauCeti.IsWeilPolynomial.nextCoeff_eq_mul_sqrt_iff`,
  `TauCeti.IsWeilPolynomial.nextCoeff_eq_neg_mul_sqrt_iff`: the two equality cases.
* `TauCeti.IsWeilPolynomial.abs_virtualCurveCount_sub_le`: **Serre's bound**
  `|N_r - (q ^ r + 1)| ≤ g ⌊2 √(q ^ r)⌋`.
* `TauCeti.IsWeilPolynomial.virtualCurveCount_eq_add_iff`,
  `TauCeti.IsWeilPolynomial.virtualCurveCount_eq_sub_iff`: equality in the upper and in the lower
  bound.

## References

* J.-P. Serre, *Lectures on N_X(p)*, Research Notes in Mathematics 11, CRC Press, 2012,
  Theorem 4.10, p. 46, and §4.7.2.2, p. 48.
-/

public section

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- The roots of the real Weil polynomial lie strictly between `-(m + 1)` and `m + 1`, where
`m = ⌊2 √q⌋`. -/
private theorem abs_lt_of_mem_aroots (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P)
    {x : ℝ} (hx : x ∈ (realWeilPolynomial q g P).aroots ℝ) : |x| < Nat.sqrt (4 * q) + 1 := by
  refine (hP.abs_le_of_mem_aroots_realWeilPolynomial hs hx).trans_lt ?_
  have h : 2 * √(q : ℝ) = √((4 * q : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg 4), Nat.cast_ofNat,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h]
  exact Real.real_sqrt_lt_nat_sqrt_succ

/-- The upper bound for the sum of the roots of `P`, and its equality case. -/
private theorem neg_nextCoeff_le_and (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) :
    -P.nextCoeff ≤ g * Nat.sqrt (4 * q) ∧ (-P.nextCoeff = g * Nat.sqrt (4 * q) →
      realWeilPolynomial q g P = (X - C (Nat.sqrt (4 * q) : ℤ)) ^ g) := by
  have hm := hP.monic_realWeilPolynomial hs
  have hsp := hP.splits_realWeilPolynomial hs
  have hlt : ∀ x ∈ (realWeilPolynomial q g P).aroots ℝ, x < ((Nat.sqrt (4 * q) : ℤ) : ℝ) + 1 :=
    fun x hx ↦ by simpa using (abs_lt.1 (abs_lt_of_mem_aroots hP hs hx)).2
  have h₁ := hm.neg_nextCoeff_le_natDegree_mul hsp hlt
  have h₂ := hm.neg_nextCoeff_eq_natDegree_mul_iff_of_lt hsp hlt
  rw [hP.nextCoeff_realWeilPolynomial hs, hP.natDegree_realWeilPolynomial hs] at h₁ h₂
  exact ⟨h₁, h₂.1⟩

/-- The lower bound for the sum of the roots of `P`, and its equality case. -/
private theorem le_neg_nextCoeff_and (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) :
    g * -(Nat.sqrt (4 * q) : ℤ) ≤ -P.nextCoeff ∧ (-P.nextCoeff = g * -(Nat.sqrt (4 * q) : ℤ) →
      realWeilPolynomial q g P = (X - C (-(Nat.sqrt (4 * q) : ℤ))) ^ g) := by
  have hm := hP.monic_realWeilPolynomial hs
  have hsp := hP.splits_realWeilPolynomial hs
  have hgt : ∀ x ∈ (realWeilPolynomial q g P).aroots ℝ,
      ((-(Nat.sqrt (4 * q) : ℤ) : ℤ) : ℝ) - 1 < x := fun x hx ↦ by
    have := (abs_lt.1 (abs_lt_of_mem_aroots hP hs hx)).1
    push_cast
    linarith
  have h₁ := hm.natDegree_mul_le_neg_nextCoeff hsp hgt
  have h₂ := hm.neg_nextCoeff_eq_natDegree_mul_iff_of_gt hsp hgt
  rw [hP.nextCoeff_realWeilPolynomial hs, hP.natDegree_realWeilPolynomial hs] at h₁ h₂
  exact ⟨h₁, h₂.1⟩

/-- A symmetric Weil polynomial whose real Weil polynomial is `(X - m) ^ g` is
`(X ^ 2 - m X + q) ^ g`. -/
private theorem eq_of_realWeilPolynomial_eq (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) {m : ℤ} (h : realWeilPolynomial q g P = (X - C m) ^ g) :
    P = (X ^ 2 - C m * X + C (q : ℤ)) ^ g := by
  rw [hP.eq_weilLift_realWeilPolynomial hs, h]
  simpa using weilLift_prod_X_sub_C (q : ℤ) (Multiset.replicate g m)

/-- The next-to-leading coefficient of `(X ^ 2 - m X + q) ^ g` is `-g m`. -/
private theorem nextCoeff_pow_eq (m q : ℤ) (g : ℕ) :
    ((X ^ 2 - C m * X + C q) ^ g).nextCoeff = -(g * m) := by
  have h := weilPowerSum_X_sq_sub_C_mul_X_add_C m q 1
  rw [weilPowerSum_one, dickson_one, eval_X] at h
  rw [(monic_X_sq_sub_C_mul_X_add_C m q).nextCoeff_pow, neg_eq_iff_eq_neg.1 h, nsmul_eq_mul,
    mul_neg]

/-- **Serre's bound for the trace.** For a Weil `q`-polynomial `P` which is `q`-symmetric of genus
`g`, the coefficient of `X ^ (2 g - 1)`, which is minus the sum of the roots of `P`, has absolute
value at most `g ⌊2 √q⌋`. -/
theorem IsWeilPolynomial.abs_nextCoeff_le (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : |P.nextCoeff| ≤ g * Nat.sqrt (4 * q) := by
  have h₁ := (neg_nextCoeff_le_and hP hs).1
  have h₂ := (le_neg_nextCoeff_and hP hs).1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The equality case of Serre's bound, at the smallest trace.** The coefficient of
`X ^ (2 g - 1)` in `P` is `g m`, for `m = ⌊2 √q⌋`, exactly when `P = (X ^ 2 + m X + q) ^ g`. -/
theorem IsWeilPolynomial.nextCoeff_eq_mul_sqrt_iff (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : P.nextCoeff = g * Nat.sqrt (4 * q) ↔
      P = (X ^ 2 + C (Nat.sqrt (4 * q) : ℤ) * X + C (q : ℤ)) ^ g := by
  have hC : (X ^ 2 + C (Nat.sqrt (4 * q) : ℤ) * X + C (q : ℤ)) ^ g =
      (X ^ 2 - C (-(Nat.sqrt (4 * q) : ℤ)) * X + C (q : ℤ)) ^ g := by
    rw [C_neg, neg_mul, sub_neg_eq_add]
  rw [hC]
  refine ⟨fun h ↦ eq_of_realWeilPolynomial_eq hP hs ((le_neg_nextCoeff_and hP hs).2 ?_), fun h ↦ ?_⟩
  · rw [h, mul_neg]
  · rw [h, nextCoeff_pow_eq, mul_neg, neg_neg]

/-- **The equality case of Serre's bound, at the largest trace.** The coefficient of
`X ^ (2 g - 1)` in `P` is `-g m`, for `m = ⌊2 √q⌋`, exactly when `P = (X ^ 2 - m X + q) ^ g`. -/
theorem IsWeilPolynomial.nextCoeff_eq_neg_mul_sqrt_iff (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) : P.nextCoeff = -(g * Nat.sqrt (4 * q)) ↔
      P = (X ^ 2 - C (Nat.sqrt (4 * q) : ℤ) * X + C (q : ℤ)) ^ g := by
  refine ⟨fun h ↦ eq_of_realWeilPolynomial_eq hP hs ((neg_nextCoeff_le_and hP hs).2 ?_), fun h ↦ ?_⟩
  · rw [h, neg_neg]
  · rw [h, nextCoeff_pow_eq]

/-- The curve count `N_r` in terms of the next-to-leading coefficient of the `r`-th Weil power. -/
private theorem virtualCurveCount_eq_add_nextCoeff (hP : P.Monic) (r : ℕ) :
    virtualCurveCount q hP r = q ^ r + 1 + (weilPower hP r).nextCoeff := by
  rw [virtualCurveCount_def, weilPowerSum_eq_neg_nextCoeff, sub_neg_eq_add]

/-- **Serre's bound.** For a Weil `q`-polynomial `P` which is `q`-symmetric of genus `g`, the curve
counts satisfy `|N_r - (q ^ r + 1)| ≤ g ⌊2 √(q ^ r)⌋`. -/
theorem IsWeilPolynomial.abs_virtualCurveCount_sub_le (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) (r : ℕ) :
    |virtualCurveCount q hP.monic r - (q ^ r + 1)| ≤ g * Nat.sqrt (4 * q ^ r) := by
  rw [virtualCurveCount_eq_add_nextCoeff, add_sub_cancel_left]
  exact (hP.weilPower r).abs_nextCoeff_le (hs.weilPower hP.monic r)

/-- **Equality in Serre's upper bound.** The curve count `N_r` is `q ^ r + 1 + g m`, for
`m = ⌊2 √(q ^ r)⌋`, exactly when the `r`-th Weil power of `P` is `(X ^ 2 + m X + q ^ r) ^ g`. For
`r = 1` the Weil power is `P` itself (`TauCeti.weilPower_one`). -/
theorem IsWeilPolynomial.virtualCurveCount_eq_add_iff (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) (r : ℕ) :
    virtualCurveCount q hP.monic r = q ^ r + 1 + g * Nat.sqrt (4 * q ^ r) ↔
      TauCeti.weilPower hP.monic r =
        (X ^ 2 + C (Nat.sqrt (4 * q ^ r) : ℤ) * X + C ((q : ℤ) ^ r)) ^ g := by
  rw [virtualCurveCount_eq_add_nextCoeff, add_right_inj,
    (hP.weilPower r).nextCoeff_eq_mul_sqrt_iff (hs.weilPower hP.monic r), Nat.cast_pow]

/-- **Equality in Serre's lower bound.** The curve count `N_r` is `q ^ r + 1 - g m`, for
`m = ⌊2 √(q ^ r)⌋`, exactly when the `r`-th Weil power of `P` is `(X ^ 2 - m X + q ^ r) ^ g`. For
`r = 1` the Weil power is `P` itself (`TauCeti.weilPower_one`). -/
theorem IsWeilPolynomial.virtualCurveCount_eq_sub_iff (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) (r : ℕ) :
    virtualCurveCount q hP.monic r = q ^ r + 1 - g * Nat.sqrt (4 * q ^ r) ↔
      TauCeti.weilPower hP.monic r =
        (X ^ 2 - C (Nat.sqrt (4 * q ^ r) : ℤ) * X + C ((q : ℤ) ^ r)) ^ g := by
  rw [virtualCurveCount_eq_add_nextCoeff, sub_eq_add_neg, add_right_inj,
    (hP.weilPower r).nextCoeff_eq_neg_mul_sqrt_iff (hs.weilPower hP.monic r), Nat.cast_pow]

end TauCeti
