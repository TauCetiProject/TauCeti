/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.PointCount
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.NumberTheory.WeilPolynomial.QuadraticFactorization
import TauCeti.NumberTheory.WeilPolynomial.RealWeil.Basic

/-!
# Ihara's bound for the curve counts of a symmetric Weil polynomial

Let `P` be a Weil `q`-polynomial which is `q`-symmetric of genus `g`, with virtual curve counts
`N_r`. If `x₁, …, x_g` are the roots of its real Weil polynomial, then `N_1 = q + 1 - ∑ xᵢ` and
`N_2 = q ^ 2 + 1 - ∑ (xᵢ ^ 2 - 2 q)`, so the Cauchy–Schwarz inequality
`(∑ xᵢ) ^ 2 ≤ g ∑ xᵢ ^ 2` relates `N_1` and `N_2`. For the Weil polynomial of a curve, every point
over the field with `q` elements is a point over the field with `q ^ 2` elements, so `N_1 ≤ N_2`.
Under this hypothesis the relation becomes a quadratic inequality for `N_1`, and gives Ihara's bound
`N_1 ≤ q + 1 + (√((8 q + 1) g ^ 2 + 4 (q ^ 2 - q) g) - g) / 2`.

For large `g` it is better than the Weil bound `N_1 ≤ q + 1 + 2 g √q`: under the same hypothesis and
for `0 < q`, the latter can be an equality only if `2 g ≤ q - √q`.

The hypothesis `N_1 ≤ N_2` fails for some symmetric Weil polynomials, such as `(X ^ 2 - 2) ^ 2` at
`q = 2`. It holds for the polynomials satisfying `TauCeti.IsJacobianCompatible`. All results are
stated for `N_r` and `N_{2r}`, that is over the field with `q ^ r` elements.

## Main results

* `TauCeti.IsWeilPolynomial.weilPowerSum_sq_le`: the Cauchy–Schwarz inequality
  `s_r ^ 2 ≤ g (s_{2r} + 2 g q ^ r)` for the power sums `s_r` of the roots of `P`.
* `TauCeti.IsWeilPolynomial.virtualCurveCount_le_of_virtualCurveCount_le`: **Ihara's
  bound** for `N_r`, if `N_r ≤ N_{2r}`.
* `TauCeti.IsWeilPolynomial.two_mul_genus_le_of_virtualCurveCount_eq`: if `0 < q`,
  `N_r ≤ N_{2r}` and `N_r` attains the Weil bound, then `2 g ≤ q ^ r - √q ^ r`.

## References

* Y. Ihara, *Some remarks on the number of rational points of algebraic curves over finite fields*,
  J. Fac. Sci. Univ. Tokyo 28 (1981), 721–724.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer (2009), Proposition 5.3.3.
-/

public section

namespace TauCeti

open Polynomial

variable {q g : ℕ} {P : ℤ[X]}

/-- The case `r = 1` of `IsWeilPolynomial.weilPowerSum_sq_le`. -/
private theorem weilPowerSum_one_sq_le (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) :
    weilPowerSum hP.monic 1 ^ 2 ≤ g * (weilPowerSum hP.monic 2 + 2 * g * q) := by
  have hcard := hP.card_aroots_realWeilPolynomial hs
  have h := Multiset.sq_sum_le_card_mul_sum_sq ((realWeilPolynomial q g P).aroots ℝ)
  have h₁ := hP.weilPowerSum_eq_sum_dickson hs 1
  have h₂ := hP.weilPowerSum_eq_sum_dickson hs 2
  simp only [dickson_one, eval_X, Multiset.map_id'] at h₁
  have hD (x : ℝ) : (dickson 1 (q : ℝ) 2).eval x = x ^ 2 - 2 * q := by
    rw [dickson_two]
    norm_num
    ring
  simp only [hD, Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hcard,
    nsmul_eq_mul] at h₂
  rw [hcard, ← h₁] at h
  have : ((weilPowerSum hP.monic 1 : ℤ) : ℝ) ^ 2 ≤
      g * ((weilPowerSum hP.monic 2 : ℤ) + 2 * g * q) := by
    rw [h₂]
    linarith
  exact_mod_cast this

/-- **The Cauchy–Schwarz inequality for the power sums of a symmetric Weil polynomial.** If `P` is a
Weil `q`-polynomial which is `q`-symmetric of genus `g`, then the power sums `s_r` of its roots
satisfy `s_r ^ 2 ≤ g (s_{2r} + 2 g q ^ r)`. -/
theorem IsWeilPolynomial.weilPowerSum_sq_le (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) (r : ℕ) :
    weilPowerSum hP.monic r ^ 2 ≤ g * (weilPowerSum hP.monic (2 * r) + 2 * g * q ^ r) := by
  have h := weilPowerSum_one_sq_le (hP.weilPower r) (hs.weilPower hP.monic r)
  rwa [weilPowerSum_weilPower, weilPowerSum_weilPower, mul_one, mul_comm r, Nat.cast_pow] at h

/-- If `N_r ≤ N_{2r}`, then `t = N_r - (q ^ r + 1)` satisfies Ihara's quadratic inequality
`t ^ 2 + g t ≤ g ((q ^ r) ^ 2 - q ^ r + 2 g q ^ r)`. -/
private theorem sq_add_mul_le (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) {r : ℕ}
    (h : virtualCurveCount q hP.monic r ≤ virtualCurveCount q hP.monic (2 * r)) :
    ((virtualCurveCount q hP.monic r : ℝ) - (q ^ r + 1)) ^ 2 +
      g * ((virtualCurveCount q hP.monic r : ℝ) - (q ^ r + 1)) ≤
        g * (((q : ℝ) ^ r) ^ 2 - q ^ r + 2 * g * q ^ r) := by
  have hCS := hP.weilPowerSum_sq_le hs r
  rw [virtualCurveCount_def, virtualCurveCount_def, mul_comm 2 r, pow_mul] at h
  rw [mul_comm 2 r] at hCS
  have key : (weilPowerSum hP.monic r) ^ 2 - g * weilPowerSum hP.monic r ≤
      g * (((q : ℤ) ^ r) ^ 2 - q ^ r + 2 * g * q ^ r) := by
    have := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg g)
    linarith
  rw [virtualCurveCount_def]
  push_cast
  have : ((weilPowerSum hP.monic r : ℤ) : ℝ) ^ 2 - g * (weilPowerSum hP.monic r : ℤ) ≤
      g * (((q : ℝ) ^ r) ^ 2 - q ^ r + 2 * g * q ^ r) := by exact_mod_cast key
  linarith

/-- **Ihara's bound.** Let `P` be a Weil `q`-polynomial which is `q`-symmetric of genus `g`, and let
`N_r ≤ N_{2r}`, as for the Weil polynomial of a curve. Then, with `Q = q ^ r`,
`N_r ≤ Q + 1 + (√((8 Q + 1) g ^ 2 + 4 (Q ^ 2 - Q) g) - g) / 2`. -/
theorem IsWeilPolynomial.virtualCurveCount_le_of_virtualCurveCount_le
    (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) {r : ℕ}
    (h : virtualCurveCount q hP.monic r ≤ virtualCurveCount q hP.monic (2 * r)) :
    (virtualCurveCount q hP.monic r : ℝ) ≤ q ^ r + 1 +
      (√((8 * q ^ r + 1) * g ^ 2 + 4 * (((q : ℝ) ^ r) ^ 2 - q ^ r) * g) - g) / 2 := by
  have hq := sq_add_mul_le hP hs h
  have hsqrt : 2 * ((virtualCurveCount q hP.monic r : ℝ) - (q ^ r + 1)) + g ≤
      √((8 * q ^ r + 1) * g ^ 2 + 4 * (((q : ℝ) ^ r) ^ 2 - q ^ r) * g) :=
    Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- **The genus bound for a maximal count.** Let `0 < q`, let `P` be a Weil `q`-polynomial which is
`q`-symmetric of genus `g`, and let `N_r ≤ N_{2r}`, as for the Weil polynomial of a curve. If `N_r`
attains the Weil bound `q ^ r + 1 + 2 g √q ^ r`, then `2 g ≤ q ^ r - √q ^ r`. -/
theorem IsWeilPolynomial.two_mul_genus_le_of_virtualCurveCount_eq (hq : 0 < q)
    (hP : IsWeilPolynomial q P) (hs : IsWeilSymmetric q g P) {r : ℕ}
    (h : virtualCurveCount q hP.monic r ≤ virtualCurveCount q hP.monic (2 * r))
    (hmax : (virtualCurveCount q hP.monic r : ℝ) = q ^ r + 1 + 2 * g * √q ^ r) :
    (2 * g : ℝ) ≤ q ^ r - √q ^ r := by
  have key := sq_add_mul_le hP hs h
  have hsq : (q : ℝ) ^ r = (√q ^ r) ^ 2 := by
    rw [pow_right_comm, Real.sq_sqrt (Nat.cast_nonneg q)]
  have h1 : 1 ≤ √(q : ℝ) ^ r := one_le_pow₀ (Real.one_le_sqrt.2 (by exact_mod_cast hq))
  rw [hmax, hsq] at key
  rw [hsq]
  generalize √(q : ℝ) ^ r = s at *
  rcases g.eq_zero_or_pos with rfl | hg
  · simp only [Nat.cast_zero, mul_zero]
    nlinarith
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  -- divide the inequality `2 g ^ 2 s (s + 1) ≤ g s ^ 2 (s - 1) (s + 1)` by `g s (s + 1)`
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos hg' (by linarith)) (by linarith : 0 < s + 1))
  linarith

end TauCeti
