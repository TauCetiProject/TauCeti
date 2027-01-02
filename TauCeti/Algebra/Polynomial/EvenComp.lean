/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import TauCeti.Algebra.Polynomial.Comp.NegX

/-!
# Even polynomials are polynomials in `X²`

A polynomial fixed by the substitution `X ↦ -X`, over a coefficient ring in which `2` is not a
zero divisor, for example one without additive torsion, is a polynomial in `X²`
(`Polynomial.comp_neg_X_eq_self_iff_mem_adjoin_X_sq`). This is the invariant theory of the group of
order two acting on a line. Translating by `1` shows that, over such a ring, a polynomial fixed by
the reflection `X ↦ -X - 2` is a polynomial in `X² + 2X`
(`Polynomial.exists_eq_comp_X_sq_add_two_mul_X_of_comp_neg_X_sub_two_eq`).

The subalgebra `R[X²]` consists of the polynomials `r(X²)` (`Polynomial.mem_adjoin_X_sq_iff`).
Over a nontrivial ring, `X` itself is not a polynomial in `X²` (`Polynomial.X_notMem_adjoin_X_sq`),
and the substitution `X ↦ -X` is an involution (`Polynomial.algEquivAevalNegX_sq`).
The polynomials `X² - μ`, and their products, are even (`Polynomial.X_sq_sub_C_comp_neg_X`,
`Polynomial.prod_X_sq_sub_C_comp_neg_X`).
-/

public section

namespace Polynomial

/-- The subalgebra `R[X²]` consists of the polynomials of the form `r(X²)`. -/
theorem mem_adjoin_X_sq_iff {R : Type*} [CommSemiring R] {p : R[X]} :
    p ∈ Algebra.adjoin R {(X ^ 2 : R[X])} ↔ ∃ r : R[X], r.comp (X ^ 2) = p := by
  simp only [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range, comp_eq_aeval]

/-- **The natural map `R[X²] → R[X]` is not surjective** over a nontrivial ring: `X` is not a
polynomial in `X²`. -/
theorem X_notMem_adjoin_X_sq {R : Type*} [CommSemiring R] [Nontrivial R] :
    (X : R[X]) ∉ Algebra.adjoin R {(X ^ 2 : R[X])} := by
  rw [mem_adjoin_X_sq_iff]
  rintro ⟨r, hr⟩
  have h : (expand R 2 r).coeff 1 = 1 := by
    rw [expand_eq_comp_X_pow]
    exact congrArg (·.coeff 1) hr |>.trans coeff_X_one
  rw [coeff_expand two_pos] at h
  simp at h

/-- A polynomial in the square of the variable is even. -/
@[simp] theorem comp_sq_comp_neg {R : Type*} [Ring R] (p : R[X]) :
    (p.comp (X ^ 2)).comp (-X) = p.comp (X ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, add_comp, hp, hq]
  | monomial n a =>
    rw [monomial_comp, C_mul_comp, ← pow_mul, X_pow_comp, (even_two.mul_right n).neg_pow]

/-- Multiplying a polynomial in the square of the variable by `X` gives an odd polynomial. -/
theorem X_mul_comp_sq_comp_neg {R : Type*} [Ring R] (p : R[X]) :
    (X * p.comp (X ^ 2)).comp (-X) = -(X * p.comp (X ^ 2)) := by
  rw [mul_comp_neg_X, X_comp, comp_sq_comp_neg, neg_mul]

section CommRing

variable {R : Type*} [CommRing R]

/-- The automorphism `p(X) ↦ p(-X)` is an involution. -/
theorem algEquivAevalNegX_sq : (algEquivAevalNegX : R[X] ≃ₐ[R] R[X]) ^ 2 = 1 :=
  AlgEquiv.ext fun p ↦ by
    simp only [pow_two, AlgEquiv.mul_apply, algEquivAevalNegX_apply, ← comp_eq_aeval,
      comp_neg_X_comp_neg_X, AlgEquiv.one_apply]

/-- The polynomial `X² - μ` is even. -/
theorem X_sq_sub_C_comp_neg_X (μ : R) : (X ^ 2 - C μ : R[X]).comp (-X) = X ^ 2 - C μ := by
  simp [sub_comp]

/-- A product of polynomials `X² - μᵢ` is even. -/
theorem prod_X_sq_sub_C_comp_neg_X {ι : Type*} (s : Finset ι) (μ : ι → R) :
    (∏ i ∈ s, (X ^ 2 - C (μ i)) : R[X]).comp (-X) = ∏ i ∈ s, (X ^ 2 - C (μ i)) := by
  simp [prod_comp, sub_comp]

/-- **Even polynomials are polynomials in `X²`**, over a ring in which `2` is not a zero divisor. -/
theorem comp_neg_X_eq_self_iff_mem_adjoin_X_sq (h2 : (2 : R) ∈ nonZeroDivisors R) {p : R[X]} :
    p.comp (-X) = p ↔ p ∈ Algebra.adjoin R {(X ^ 2 : R[X])} := by
  rw [mem_adjoin_X_sq_iff]
  refine ⟨fun hp ↦ ⟨contract 2 p, ?_⟩, ?_⟩
  · rw [← expand_eq_comp_X_pow]
    ext n
    rw [coeff_expand two_pos]
    split_ifs with hn
    · rw [coeff_contract two_ne_zero, Nat.div_mul_cancel hn]
    · have hc := congrArg (fun q : R[X] ↦ q.coeff n) hp
      simp only [coeff_comp_neg_X] at hc
      rw [(Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])).neg_one_pow, neg_one_mul] at hc
      exact (mem_nonZeroDivisors_iff_right.1 h2 _
        (by rw [mul_two, add_eq_zero_iff_neg_eq, hc])).symm
  · rintro ⟨r, rfl⟩
    exact comp_sq_comp_neg r

/-- **A polynomial invariant under `X ↦ -X - 2` is a polynomial in `X² + 2X`**, over a ring in
which `2` is not a zero divisor. -/
theorem exists_eq_comp_X_sq_add_two_mul_X_of_comp_neg_X_sub_two_eq
    (h2 : (2 : R) ∈ nonZeroDivisors R) {q : R[X]} (hq : q.comp (-X - 2) = q) :
    ∃ r : R[X], q = r.comp (X ^ 2 + 2 * X) := by
  have hq₁ : (q.comp (X - 1)).comp (-X) = q.comp (X - 1) := by
    conv_rhs => rw [← hq]
    rw [comp_assoc, comp_assoc]
    congr 1
    simp only [sub_comp, X_comp, one_comp, neg_comp, ofNat_comp]
    ring
  obtain ⟨r, hr⟩ := mem_adjoin_X_sq_iff.1 ((comp_neg_X_eq_self_iff_mem_adjoin_X_sq h2).1 hq₁)
  refine ⟨r.comp (X + 1), ?_⟩
  have hcomp := congrArg (·.comp (X + 1)) hr.symm
  simp only [comp_assoc, sub_comp, X_comp, one_comp, pow_comp] at hcomp
  rw [show ((X : R[X]) + 1 - 1) = X by ring, comp_X] at hcomp
  rw [hcomp, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, one_comp]
  ring

end CommRing

end Polynomial
