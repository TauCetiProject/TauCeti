/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial

/-!
# Density of the invertible matrices, for coefficients in an algebra

Let `k` be an infinite field and let `A` be a commutative `k`-algebra. A polynomial in the matrix
entries with coefficients in `A` is determined by its values at the invertible matrices over `k`.
For `A = k` this is Mathlib's `MvPolynomial.eq_of_eval_eq_on_gl`. The general case follows from it:
apply each `k`-linear form on `A` to the coefficients.

## Main results

* `MvPolynomial.eq_of_eval_algebraMap_eq_on_gl`: two polynomials over `A` that agree at all
  invertible matrices over `k` are equal.
-/

public section

namespace MvPolynomial

/-- Let `A` be a commutative algebra over an infinite field `k`. Two polynomials in the matrix
entries with coefficients in `A` are equal if they have the same value at each invertible matrix
over `k`. -/
theorem eq_of_eval_algebraMap_eq_on_gl {m k A : Type*} [Fintype m] [DecidableEq m] [Field k]
    [Infinite k] [CommRing A] [Algebra k A] {p q : MvPolynomial (m × m) A}
    (h : ∀ g : Matrix.GeneralLinearGroup m k,
      eval (fun ij ↦ algebraMap k A ((g : Matrix m m k) ij.1 ij.2)) p =
        eval (fun ij ↦ algebraMap k A ((g : Matrix m m k) ij.1 ij.2)) q) : p = q := by
  refine sub_eq_zero.mp (MvPolynomial.ext _ _ fun d ↦ ?_)
  rw [AddMonoidAlgebra.coeff_zero, zero_apply, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  let D := p - q
  -- the polynomial over `k` whose coefficients are the values of `φ` at the coefficients of `D`
  let E : MvPolynomial (m × m) k := ∑ e ∈ D.support, monomial e (φ (D.coeff e))
  have he (x : m × m → k) : eval x E = φ (eval (fun a ↦ algebraMap k A (x a)) D) := by
    rw [map_sum, eval_eq', map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp_rw [← map_pow]
    rw [← map_prod, mul_comm (D.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hE : E = 0 := eq_of_eval_eq_on_gl fun g ↦ by
    rw [he, map_sub, h g, sub_self, map_zero, map_zero]
  have hd : E.coeff d = φ (D.coeff d) := by
    simp only [E, coeff_sum, coeff_monomial, Finset.sum_ite_eq]
    exact ite_eq_left_iff.mpr fun hs ↦ by rw [notMem_support_iff.mp hs, map_zero]
  rw [← hd, hE, AddMonoidAlgebra.coeff_zero, zero_apply]

end MvPolynomial
