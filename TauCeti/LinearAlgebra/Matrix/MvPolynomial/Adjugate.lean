/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
public import TauCeti.RingTheory.UniqueFactorizationDomain.Euclid

/-!
# The adjugate of the generic matrix

Let `X` be the generic `n × n` matrix over `R`, with entries the variables of the polynomial ring
`R[xᵢⱼ]`. The entries of its adjugate are the generic cofactors: evaluating `adj X` at the entries
of a matrix `Z` gives `adj Z`.

The diagonal entries `cᵢ = adj X i i` are the principal cofactors, the determinants of the
principal submatrices obtained by deleting row and column `i`. Evaluating at the identity matrix,
where every `cᵢ` takes the value `1`, shows that they are nonzero over a nontrivial ring. The
cofactor `adj X i' i` does not involve the variables of row `i`. Over a domain, and for a nonempty
index type `n`, a common divisor of all the `cᵢ` therefore involves no variable at all, and
evaluating at the identity matrix again shows that it is a unit. Over a unique factorization
domain, still for nonempty `n`, this gives a divisibility criterion without denominators: if `a`
divides `cᵢ ^ N * p` for every `i`, then `a` divides `p`. In terms of fractions, when `n` is
nonempty a polynomial fraction that lies in `R[xᵢⱼ][1 / cᵢ]` for every `i` is a polynomial: the
open sets `cᵢ ≠ 0` of the space of matrices cover the complement of a closed subset of codimension
at least two, across which regular functions extend. Nonemptiness cannot be dropped: for empty `n`
there is no cofactor, so the hypotheses on the `cᵢ` hold vacuously for every `a` and `p`.

## Main results

* `Matrix.aeval_adjugate_mvPolynomialX`: evaluating the generic adjugate at a matrix gives the
  adjugate of that matrix.
* `Matrix.degreeOf_adjugate_mvPolynomialX_apply_eq_zero`: the cofactor `adj X i' i` does not
  involve the variables of row `i`.
* `Matrix.adjugate_mvPolynomialX_apply_self_ne_zero`: over a nontrivial ring, the principal
  cofactors are nonzero.
* `Matrix.isUnit_of_forall_dvd_adjugate_mvPolynomialX`: over a domain and for a nonempty index
  type, a common divisor of the principal cofactors is a unit.
* `Matrix.dvd_of_forall_dvd_adjugate_mvPolynomialX_pow_mul`: over a unique factorization domain
  and for a nonempty index type, `a ∣ cᵢ ^ N * p` for every `i` implies `a ∣ p`.
-/

public section

namespace Matrix

open MvPolynomial

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Evaluating an entry of the adjugate of the generic matrix at the entries of a matrix `Z` gives
the corresponding entry of the adjugate of `Z`. -/
@[simp]
theorem aeval_adjugate_mvPolynomialX {S : Type*} [CommRing S] [Algebra R S] (Z : Matrix n n S)
    (i j : n) :
    aeval (fun p : n × n ↦ Z p.1 p.2) ((mvPolynomialX n n R).adjugate i j) = Z.adjugate i j := by
  have h := AlgHom.map_adjugate (aeval fun p : n × n ↦ Z p.1 p.2 : MvPolynomial (n × n) R →ₐ[R] S)
    (mvPolynomialX n n R)
  rw [mvPolynomialX_mapMatrix_aeval] at h
  exact congrFun (congrFun h i) j

/-- The cofactor `adj X i' i` of the generic matrix does not involve the variables of row `i`. -/
theorem degreeOf_adjugate_mvPolynomialX_apply_eq_zero (i' i j : n) :
    ((mvPolynomialX n n R).adjugate i' i).degreeOf (i, j) = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim ((mvPolynomialX n n R).adjugate i' i) 0, degreeOf_zero]
  rw [adjugate_apply]
  refine Nat.le_zero.mp ((degreeOf_det_le_sum _ (i, j) 0 fun k l ↦ ?_).trans (by simp))
  rcases eq_or_ne k i with rfl | hk
  · rw [updateRow_self, Pi.single_apply]
    split_ifs
    · rw [degreeOf_one, Pi.zero_apply]
    · rw [degreeOf_zero, Pi.zero_apply]
  · rw [updateRow_ne hk, mvPolynomialX_apply, degreeOf_X,
      ite_eq_right fun h ↦ hk (congrArg Prod.fst h).symm, Pi.zero_apply]

/-- Over a nontrivial ring, the principal cofactors of the generic matrix are nonzero: they take
the value `1` at the identity matrix. -/
theorem adjugate_mvPolynomialX_apply_self_ne_zero [Nontrivial R] (i : n) :
    (mvPolynomialX n n R).adjugate i i ≠ 0 := fun h ↦ by
  simpa [h] using aeval_adjugate_mvPolynomialX (R := R) (1 : Matrix n n R) i i

variable [IsDomain R]

/-- **A common divisor of the principal cofactors of the generic matrix is a unit**, over a
domain and for a nonempty index type. Each cofactor `adj X i i` omits the variables of row `i`, so
a common divisor is constant; its value divides the value `1` of the cofactors at the identity
matrix. For an empty index type there is no cofactor and the hypothesis holds for every
polynomial. -/
theorem isUnit_of_forall_dvd_adjugate_mvPolynomialX [Nonempty n] {p : MvPolynomial (n × n) R}
    (h : ∀ i, p ∣ (mvPolynomialX n n R).adjugate i i) : IsUnit p := by
  -- `p` involves no variable, since its degree in `x i j` is bounded by that of `adj X i i`.
  have hvars : p.vars = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by
    obtain ⟨q, hq⟩ := h v.1
    have hpq : p * q ≠ 0 := hq ▸ adjugate_mvPolynomialX_apply_self_ne_zero v.1
    have hdeg := degreeOf_mul_eq (n := v) (left_ne_zero_of_mul hpq) (right_ne_zero_of_mul hpq)
    rw [← hq, degreeOf_adjugate_mvPolynomialX_apply_eq_zero] at hdeg
    exact mem_vars_iff_degreeOf_ne_zero.mp hv (by lia)
  -- The constant `p` divides the value `1` of a principal cofactor at the identity matrix.
  rw [vars_eq_empty_iff_eq_C.mp hvars]
  obtain ⟨i⟩ := ‹Nonempty n›
  obtain ⟨q, hq⟩ := h i
  have hone := congrArg (aeval fun v : n × n ↦ (1 : Matrix n n R) v.1 v.2) hq
  rw [aeval_adjugate_mvPolynomialX, adjugate_one, one_apply_eq, map_mul,
    vars_eq_empty_iff_eq_C.mp hvars, aeval_C, Algebra.algebraMap_self_apply] at hone
  exact (IsUnit.of_mul_eq_one _ hone.symm).map C

/-- **Divisibility by clearing principal cofactors.** Over a unique factorization domain and for
a nonempty index type, if `a` divides `adj X i i ^ N * p` for every index `i` of the generic
matrix `X`, with `N` allowed to depend on `i`, then `a` divides `p`. For an empty index type the
hypothesis holds for every `a` and `p`. -/
theorem dvd_of_forall_dvd_adjugate_mvPolynomialX_pow_mul [UniqueFactorizationMonoid R]
    [Nonempty n] {a p : MvPolynomial (n × n) R}
    (h : ∀ i, ∃ N : ℕ, a ∣ (mvPolynomialX n n R).adjugate i i ^ N * p) : a ∣ p := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨i⟩ := ‹Nonempty n›
    obtain ⟨N, hN⟩ := h i
    rw [(mul_eq_zero.mp (zero_dvd_iff.mp hN)).resolve_left
      (pow_ne_zero N (adjugate_mvPolynomialX_apply_self_ne_zero i))]
  · choose N hN using h
    exact UniqueFactorizationMonoid.dvd_of_forall_dvd_mul_right_of_no_prime_factors ha
      (fun d _ hall hd ↦ hd.not_isUnit
        (isUnit_of_forall_dvd_adjugate_mvPolynomialX fun i ↦ hd.dvd_of_dvd_pow (hall i))) hN

end Matrix
