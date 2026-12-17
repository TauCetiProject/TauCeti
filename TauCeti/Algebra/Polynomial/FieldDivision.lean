/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.LinearCombination

/-!
# Linear relations between polynomials over a field

A relation `A * q + B * p = 0` between polynomials over a field says that `p` divides `A * q`;
by the Bézout identity for the gcd, `p` then divides `A * gcd p q`.  So a nonzero `A` in such a
relation has degree at least `deg p - deg (gcd p q)`: this is the degree bound behind the
nonvanishing of the principal subresultant coefficient at the degree of the gcd.

The file also records the degree of a Euclidean quotient: `natDegree (p / q) = deg p - deg q` for
`q ≠ 0` (`Polynomial.natDegree_div`), and how the remainder `p % q` changes when `p` or `q` is
multiplied by a constant (`Polynomial.C_mul_mod`, `Polynomial.mod_C_mul`): it scales with `p`, and
it does not see a nonzero scalar on `q`, so it only depends on `q` up to associates
(`Polynomial.mod_eq_of_associated`).

Two polynomials over a field that are not coprime, the first nonzero, have a common monic factor
of positive degree (`Polynomial.exists_monic_dvd_of_not_isCoprime`).
-/

public section

namespace Polynomial

section DecidableEq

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

end DecidableEq

variable {K : Type*} [Field K]

/-- For `q ≠ 0`, the Euclidean quotient `p / q` has degree `deg p - deg q` (truncated
subtraction; both sides are `0` when `deg p < deg q`). -/
theorem natDegree_div (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    (p / q).natDegree = p.natDegree - q.natDegree := by
  rw [div_def, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hq),
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))]

/-- Scaling the dividend by a field element scales the Euclidean remainder by the same element:
`(a p) % q = a (p % q)`. -/
theorem C_mul_mod (a : K) (p q : K[X]) : C a * p % q = C a * (p % q) := by
  simpa only [mod_def, smul_eq_C_mul] using smul_modByMonic (q := q * C q.leadingCoeff⁻¹) a p

/-- Multiplying the divisor by a nonzero constant does not change the Euclidean remainder:
`p % (a q) = p % q` for `a ≠ 0`. -/
@[simp]
theorem mod_C_mul {a : K} (ha : a ≠ 0) (p q : K[X]) : p % (C a * q) = p % q := by
  refine mul_left_cancel₀ (C_ne_zero.mpr ha) ?_
  rw [← C_mul_mod, mul_mod_mul_left]

/-- The Euclidean remainder only depends on the divisor up to associates: `p % q = p % q'` when
`q` and `q'` differ by a unit, for instance when `q'` is the normalization of `q`. -/
theorem mod_eq_of_associated (p : K[X]) {q q' : K[X]} (h : Associated q q') :
    p % q = p % q' := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨a, ha, hu⟩ := isUnit_iff.mp u.isUnit
  rw [← hu, mul_comm, mod_C_mul ha.ne_zero]

/-- If `f ≠ 0` and `f`, `g` are not coprime, they have a common monic factor of positive degree. -/
theorem exists_monic_dvd_of_not_isCoprime {f g : K[X]} (hf : f ≠ 0) (h : ¬IsCoprime f g) :
    ∃ u : K[X], u.Monic ∧ 0 < u.natDegree ∧ u ∣ f ∧ u ∣ g := by
  classical
  have h0 : gcd f g ≠ 0 := fun h0 ↦ hf ((gcd_eq_zero_iff f g).1 h0).1
  have hu : (gcd f g).Monic := normalize_gcd f g ▸ monic_normalize h0
  refine ⟨gcd f g, hu, ?_, gcd_dvd_left f g, gcd_dvd_right f g⟩
  rw [hu.natDegree_pos]
  rintro h1
  exact h (isRelPrime_iff_isCoprime.1 (gcd_isUnit_iff_isRelPrime.1 (h1 ▸ isUnit_one)))

end Polynomial
