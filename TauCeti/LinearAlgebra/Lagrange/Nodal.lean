/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Coefficients of nodal polynomials and products of nodal weights

Mathlib finds the second highest coefficient `-∑ᵢ vᵢ` of the nodal polynomial `∏ᵢ (X - vᵢ)`
(`Polynomial.prod_X_sub_C_nextCoeff`). This file gives the third highest coefficient through the
first two power sums of the nodes, and the absolute value of the product of all the nodal weights
`∏_{k ≠ i} (xᵢ - xₖ)⁻¹` through the Vandermonde determinant.

## Main results

* `Lagrange.two_mul_coeff_nodal_card_sub_two`: twice the coefficient of `∏ᵢ (X - vᵢ)` two below the
  leading one is `(∑ᵢ vᵢ)² - ∑ᵢ vᵢ²`.
* `Lagrange.prod_abs_nodalWeight`: `∏ᵢ |wᵢ| = (∏_{i<j} |xᵢ - xⱼ|)⁻²` for the nodal weights `wᵢ` of
  `x₀, …, xₙ₋₁`.
-/

public section

open Finset Matrix Polynomial

namespace Lagrange

/-- Twice the coefficient of a nodal polynomial two below the leading one is the square of the sum
of the nodes minus the sum of their squares. -/
theorem two_mul_coeff_nodal_card_sub_two {ι R : Type*} [CommRing R] {s : Finset ι} (hs : 2 ≤ #s)
    (v : ι → R) : 2 * (nodal s v).coeff (#s - 2) = (∑ i ∈ s, v i) ^ 2 - ∑ i ∈ s, v i ^ 2 := by
  have h := Multiset.prod_X_sub_C_coeff (s.val.map v) (k := #s - 2) (by simp)
  rw [Multiset.map_map, Multiset.card_map, card_val, Nat.sub_sub_self hs, neg_one_sq, one_mul] at h
  have hN := Multiset.sum_pow_two_eq_add_esymm (s.val.map v)
  rw [Multiset.map_map] at hN
  rw [nodal_eq, prod_eq_multiset_prod, ← Function.comp_def (fun a ↦ X - C a) v, h]
  exact (sub_eq_of_eq_add' hN).symm

/-- The product of the absolute values of the nodal weights is the inverse square of the absolute
value of the Vandermonde determinant. -/
theorem prod_abs_nodalWeight {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (x : Fin n → K) : ∏ i, |nodalWeight univ x i| = (|(vandermonde x).det| ^ 2)⁻¹ := by
  simp only [nodalWeight, abs_prod, abs_inv, prod_inv_distrib, det_vandermonde, ← compl_singleton]
  rw [← prod_prod_Ioi_mul_eq_prod_prod_off_diag fun j i ↦ |x i - x j|, sq, ← prod_mul_distrib]
  simp only [← prod_mul_distrib, abs_sub_comm (x _) (x _)]

end Lagrange
