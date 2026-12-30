/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Coordinates of the values of a polynomial in a basis of the coefficient ring

Let `B` be a commutative `A`-algebra with a finite basis `e`, and let `p` be a polynomial over `B`.
Write each variable as `x_i = ∑ k, x_{i,k} e_k` with new variables `x_{i,k}` over `A`. The
coordinates of the value of `p` are then polynomials over `A` in the new variables, of degree at
most the degree of `p`. So a system of polynomial equations over `B` becomes a system over `A`, with
`[B : A]` times as many equations and `[B : A]` times as many variables.

## Main results

* `MvPolynomial.exists_eval_sum_smul_basis_eq`: the coordinate polynomials.
-/

public section

namespace MvPolynomial

variable {ι κ A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Fintype κ]

/-- Let `e` be a finite basis of the commutative `A`-algebra `B` and `p` a polynomial over `B`.
There are polynomials `q k` over `A`, in the variables `(i, k)`, such that `∑ k, q k (z) • e k` is
the value of `p` at the point with the coordinates `∑ k, z (i, k) • e k`. The total degree of `q k`
is at most that of `p`, and the `q k` have no constant term if `p` has none. -/
theorem exists_eval_sum_smul_basis_eq (e : Module.Basis κ A B) (p : MvPolynomial ι B) :
    ∃ q : κ → MvPolynomial (ι × κ) A, (∀ k, (q k).totalDegree ≤ p.totalDegree) ∧
      (constantCoeff p = 0 → ∀ k, constantCoeff (q k) = 0) ∧
      ∀ z : ι × κ → A, eval (fun i ↦ ∑ k, z (i, k) • e k) p = ∑ k, eval z (q k) • e k := by
  -- `P` is `p` in the new variables, and `q k` has the `k`-th coordinates of its coefficients.
  let P : MvPolynomial (ι × κ) B := aeval (fun i ↦ ∑ k, C (e k) * X (i, k)) p
  let q (k : κ) : MvPolynomial (ι × κ) A :=
    ∑ m ∈ P.support, monomial m (e.repr (P.coeff m) k)
  have hP : P.totalDegree ≤ p.totalDegree := by
    refine (totalDegree_aeval_le (D := 1) p fun i _ ↦ ?_).trans_eq (mul_one _)
    refine totalDegree_finsetSum_le fun k _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact TauCeti.totalDegree_X_le _
  have hq (z : ι × κ → A) :
      eval (fun i ↦ ∑ k, z (i, k) • e k) p = ∑ k, eval z (q k) • e k := by
    have h1 : eval (fun i ↦ ∑ k, z (i, k) • e k) p = eval (algebraMap A B ∘ z) P := by
      simp only [P, ← aeval_eq_eval, comp_aeval_apply, map_sum, map_mul, aeval_C, aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, Function.comp_apply, Algebra.smul_def,
        mul_comm (e _)]
    rw [h1, eval_eq]
    simp only [q, map_sum, eval_monomial, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← e.sum_repr (P.coeff m), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Algebra.smul_def, Finsupp.prod, mul_right_comm]
  refine ⟨q, fun k ↦ totalDegree_finsetSum_le fun m hm ↦ ?_, fun h0 k ↦ ?_, hq⟩
  · exact (totalDegree_monomial_le _ _).trans ((le_totalDegree hm).trans hP)
  · have h := hq 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, ← Pi.zero_def, eval_zero, h0] at h
    exact Fintype.linearIndependent_iff.mp e.linearIndependent _ h.symm k

end MvPolynomial
