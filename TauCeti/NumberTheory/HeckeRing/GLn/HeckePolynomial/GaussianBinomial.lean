/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Hecke polynomials with Gaussian binomial coefficients

The degrees of the minuscule spherical double cosets are Gaussian binomial coefficients.
Cauchy's finite `q`-binomial theorem gives the Hecke polynomial of these degrees, including
when each degree is weighted by the corresponding power of a determinant character value.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- The reciprocal Hecke polynomial with eigenvalues `c^j [n j]_q` is
`∏ i < n, (1 - cq^i X)`, the finite `q`-Pochhammer polynomial. -/
theorem reflect_glnHeckePolynomial_gaussianBinomial {A : Type*} [CommRing A] (q c : A) (n : ℕ) :
    (glnHeckePolynomial n q (fun j ↦ c ^ (j : ℕ) * gaussianBinomial q n j)).reflect n =
      qPochhammer (C c * X) (C q) n := by
  have hprod : qPochhammer (C c * X) (C q) n =
      ∏ i ∈ range n, (1 + C q ^ i * -(C c * X)) := by
    rw [qPochhammer_def]
    exact prod_congr rfl fun _ _ ↦ by ring
  rw [hprod, prod_one_add_pow_mul_eq_sum_gaussianBinomial, glnHeckePolynomial_def, Finset.sum_range]
  have hrefsum (f : Fin (n + 1) → A[X]) :
      (∑ i, f i).reflect n = ∑ i, (f i).reflect n := by
    ext i
    simp only [coeff_reflect, finsetSum_coeff]
  rw [hrefsum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [reflect_C_mul_X_pow, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self k.is_le,
    ← map_gaussianBinomial (C : A →+* A[X]), neg_eq_neg_one_mul (C c * X), mul_pow, mul_pow]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- The monic Hecke polynomial with eigenvalues `c^j [n j]_q` factors as
`∏ i < n, (X - cq^i)`. -/
theorem glnHeckePolynomial_gaussianBinomial {A : Type*} [CommRing A] (q c : A) (n : ℕ) :
    glnHeckePolynomial n q (fun j ↦ c ^ (j : ℕ) * gaussianBinomial q n j) =
      ∏ i ∈ range n, (X - C (c * q ^ i)) := by
  apply (Function.Involutive.injective (f := reflect n) fun _ ↦ reflect_reflect)
  rw [reflect_glnHeckePolynomial_gaussianBinomial, qPochhammer_def]
  have hreflect := reflect_prod (range n) (fun i ↦ X - C (c * q ^ i)) (fun _ ↦ 1)
    (fun i _ ↦ natDegree_X_sub_C_le _)
  rw [sum_const_nat (fun _ _ ↦ rfl), card_range, mul_one] at hreflect
  rw [hreflect]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [reflect_sub, reflect_one_X, reflect_C, pow_one, C_mul, map_pow]
  ring

end TauCeti
