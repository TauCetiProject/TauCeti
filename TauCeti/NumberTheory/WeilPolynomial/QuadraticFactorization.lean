/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
public import Mathlib.Basic.Real.Basic
import TauCeti.NumberTheory.WeilPolynomial.RealWeil

/-!
# The quadratic factorization of a symmetric Weil polynomial

Let `P` be a Weil `q`-polynomial which is `q`-symmetric of genus `g`. Its real Weil polynomial `h`
is monic of degree `g`, and all its roots `x₁, …, x_g` are real numbers in `[-2 √q, 2 √q]`. Over
`ℝ`, `P = ∏ (X ^ 2 - xᵢ X + q)`: the two roots of the `i`-th factor are a pair `α`, `q / α` of
roots of `P` with sum `xᵢ`. Therefore the `r`-th power sum of the roots of `P` is `∑ D_r(xᵢ)`, where
`D_r` is the Dickson polynomial `dickson 1 q r`, with `D_1 = X` and `D_2 = X ^ 2 - 2 q`.

This turns statements about the power sums of `P`, and so about the virtual curve counts, into
statements about `g` real numbers which are the roots of an integer polynomial.

## Main results

* `TauCeti.IsWeilPolynomial.map_eq_multiset_prod_X_sq_sub_C_mul_X_add_C`: the factorization of `P`
  over `ℝ`.
* `TauCeti.weilPowerSum_X_sq_sub_C_mul_X_add_C`: the power sums of `X ^ 2 - x X + q` are the
  Dickson values `D_r(x)`, over any commutative ring.
* `TauCeti.IsWeilPolynomial.weilPowerSum_eq_sum_dickson`: the power sums of `P` in terms of the
  roots of its real Weil polynomial.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), 521–560, Chapter 2, pp. 527–528.
-/

public section

namespace TauCeti

open Polynomial

section Quadratic

variable {R : Type*} [CommRing R]

/-- The polynomial `X ^ 2 - x X + q` is monic. -/
theorem monic_X_sq_sub_C_mul_X_add_C (x q : R) : (X ^ 2 - C x * X + C q : R[X]).Monic := by
  monicity!

/-- **The power sums of a quadratic polynomial are Dickson values**: the `r`-th power sum of the
roots of `X ^ 2 - x X + q` is `(dickson 1 q r).eval x`. -/
@[simp]
theorem weilPowerSum_X_sq_sub_C_mul_X_add_C (x q : R) (r : ℕ) :
    weilPowerSum (monic_X_sq_sub_C_mul_X_add_C x q) r = (dickson 1 q r).eval x := by
  nontriviality R
  have hdeg : (X ^ 2 - C x * X + C q : R[X]).natDegree = 2 := by compute_degree!
  induction r using Nat.twoStepInduction with
  | zero => rw [weilPowerSum_zero, hdeg]; norm_num
  | one =>
    rw [weilPowerSum_one, nextCoeff_of_natDegree_pos (by omega), hdeg]
    simp [coeff_C]
  | more r ih₀ ih₁ =>
    have hrec : AdjoinRoot.root (X ^ 2 - C x * X + C q) ^ (r + 2) =
        x • AdjoinRoot.root (X ^ 2 - C x * X + C q) ^ (r + 1) -
          q • AdjoinRoot.root (X ^ 2 - C x * X + C q) ^ r := by
      have h := AdjoinRoot.eval₂_root (X ^ 2 - C x * X + C q)
      simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X] at h
      rw [Algebra.smul_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      linear_combination AdjoinRoot.root (X ^ 2 - C x * X + C q) ^ r * h
    rw [weilPowerSum_eq_trace] at ih₀ ih₁ ⊢
    simp [hrec, ih₀, ih₁]

/-- The next-to-leading coefficient of `(X ^ 2 - x X + q) ^ n` is `-(n * x)`. -/
theorem nextCoeff_X_sq_sub_C_mul_X_add_C_pow (x q : R) (n : ℕ) :
    ((X ^ 2 - C x * X + C q) ^ n).nextCoeff = -(n * x) := by
  have h := weilPowerSum_X_sq_sub_C_mul_X_add_C x q 1
  rw [weilPowerSum_one, dickson_one, eval_X] at h
  rw [(monic_X_sq_sub_C_mul_X_add_C x q).nextCoeff_pow, neg_eq_iff_eq_neg.1 h, nsmul_eq_mul,
    mul_neg]

end Quadratic

variable {q g : ℕ} {P : ℤ[X]}

/-- **The quadratic factorization of a symmetric Weil polynomial.** Over `ℝ`, a `q`-symmetric Weil
`q`-polynomial of genus `g` is the product of the `g` polynomials `X ^ 2 - x X + q`, where `x` runs
over the roots of its real Weil polynomial with multiplicity. -/
theorem IsWeilPolynomial.map_eq_multiset_prod_X_sq_sub_C_mul_X_add_C (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) :
    P.map (algebraMap ℤ ℝ) = (((realWeilPolynomial q g P).aroots ℝ).map fun x ↦
      X ^ 2 - C x * X + C (q : ℝ)).prod := by
  have hsp := hP.splits_realWeilPolynomial hs
  have hm := (hs.monic_realWeilPolynomial hP.monic).map (algebraMap ℤ ℝ)
  have h := weilLift_multiset_prod_X_sub_C (q : ℝ) ((realWeilPolynomial q g P).aroots ℝ)
  rw [hP.card_aroots_realWeilPolynomial hs, aroots_def, ← hsp.eq_prod_roots_of_monic hm] at h
  rw [aroots_def, ← h]
  conv_lhs => rw [hP.eq_weilLift_realWeilPolynomial hs, map_weilLift, map_natCast]

/-- **The power sums of a symmetric Weil polynomial.** The `r`-th power sum of the roots of `P` is
the sum of the Dickson values `D_r(x)`, where `D_r = dickson 1 q r` and `x` runs over the roots of
the real Weil polynomial with multiplicity. -/
theorem IsWeilPolynomial.weilPowerSum_eq_sum_dickson (hP : IsWeilPolynomial q P)
    (hs : IsWeilSymmetric q g P) (r : ℕ) :
    ((weilPowerSum hP.monic r : ℤ) : ℝ) =
      (((realWeilPolynomial q g P).aroots ℝ).map fun x ↦ (dickson 1 (q : ℝ) r).eval x).sum := by
  rw [← eq_intCast (algebraMap ℤ ℝ), map_weilPowerSum]
  simp only [hP.map_eq_multiset_prod_X_sq_sub_C_mul_X_add_C hs]
  rw [weilPowerSum_multiset_prod _ fun x ↦ monic_X_sq_sub_C_mul_X_add_C x (q : ℝ)]
  simp only [weilPowerSum_X_sq_sub_C_mul_X_add_C]

end TauCeti
