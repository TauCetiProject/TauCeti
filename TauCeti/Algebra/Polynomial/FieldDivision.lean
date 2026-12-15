/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-!
# Linear relations between polynomials over a field

A relation `A * q + B * p = 0` between polynomials over a field says that `p` divides `A * q`;
by the Bézout identity for the gcd, `p` then divides `A * gcd p q`.  So a nonzero `A` in such a
relation has degree at least `deg p - deg (gcd p q)`: this is the degree bound behind the
nonvanishing of the principal subresultant coefficient at the degree of the gcd.

Two polynomials over a field that are not coprime have a monic irreducible common factor
(`Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime`).

The file also records the degree of a Euclidean quotient: `natDegree (p / q) = deg p - deg q` for
`q ≠ 0` (`Polynomial.natDegree_div`).
-/

public section

namespace Polynomial

section

variable {K : Type*} [Field K]

/-- Two polynomials over a field that are not coprime have a monic irreducible common
factor.

Adapted from B. Braams, `lean-COMB`,
`COMB/Hypergeometric/Gosper.lean` (https://github.com/bjbraams/lean-COMB). -/
theorem exists_monic_irreducible_dvd_of_not_isCoprime {x y : K[X]} (hxy : ¬IsCoprime x y) :
    ∃ u : K[X], Irreducible u ∧ u.Monic ∧ u ∣ x ∧ u ∣ y := by
  by_contra hcon
  refine hxy (isCoprime_of_irreducible_dvd (fun h ↦ hcon ⟨X, irreducible_X, monic_X,
    h.1 ▸ dvd_zero X, h.2 ▸ dvd_zero X⟩) fun z hz hzx hzy ↦ ?_)
  obtain ⟨u, hum, hu, huz⟩ := exists_monic_irreducible_factor z hz.not_isUnit
  exact hcon ⟨u, hu, hum, huz.trans hzx, huz.trans hzy⟩

end

variable {K : Type*} [Field K] [DecidableEq K]

/-- In a relation `A * q + B * p = 0`, if `A` has degree below `deg p - deg (gcd p q)`, then
`A = 0`. -/
theorem eq_zero_of_mul_add_mul_eq_zero_of_degree_lt {p q A B : K[X]}
    (hAB : A * q + B * p = 0)
    (hA : A.degree < ((p.natDegree - (EuclideanDomain.gcd p q).natDegree : ℕ) : WithBot ℕ)) :
    A = 0 := by
  by_contra hA0
  have hlt := (natDegree_lt_iff_degree_lt hA0).mpr hA
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hlt
  have hg : EuclideanDomain.gcd p q ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  -- Bézout: `A * gcd p q = A * (p * gcdA p q + q * gcdB p q)` is a multiple of `p`.
  have hdvd : p ∣ A * EuclideanDomain.gcd p q :=
    ⟨A * EuclideanDomain.gcdA p q - B * EuclideanDomain.gcdB p q, by
      rw [EuclideanDomain.gcd_eq_gcd_ab]
      linear_combination EuclideanDomain.gcdB p q * hAB⟩
  have := (natDegree_le_of_dvd hdvd (mul_ne_zero hA0 hg)).trans natDegree_mul_le
  omega

omit [DecidableEq K] in
/-- For `q ≠ 0`, the Euclidean quotient `p / q` has degree `deg p - deg q` (truncated
subtraction; both sides are `0` when `deg p < deg q`). -/
theorem natDegree_div (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    (p / q).natDegree = p.natDegree - q.natDegree := by
  rw [div_def, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hq),
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))]

end Polynomial
