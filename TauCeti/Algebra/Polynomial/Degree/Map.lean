/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Degrees of a polynomial under two coefficient maps

If two ring homomorphisms `φ` and `ψ` send exactly the same coefficients of a polynomial `p` to
zero, then `p.map φ` vanishes exactly when `p.map ψ` does, and the two have the same degree. This
is how the zero pattern of finitely many coefficients fixes the degrees of specialized
polynomials, for instance at two points of a base set on which a projection set used in
cylindrical algebraic decomposition is sign-invariant.

At the other extreme, a ring homomorphism `φ` sending every coefficient of `p` below the leading
one to zero maps `p` to `φ p.leadingCoeff * X ^ p.natDegree`
(`Polynomial.map_eq_C_mul_X_pow_of_map_coeff_eq_zero`), which is `X ^ p.natDegree` for monic `p`
(`Polynomial.Monic.map_eq_X_pow_of_map_coeff_eq_zero`). Conversely, a ring homomorphism mapping
a polynomial to `X ^ n` sends every coefficient other than the `n`-th to zero
(`Polynomial.map_coeff_eq_zero_of_map_eq_X_pow`).

Monic polynomials, possibly over different semirings, with the same image under two ring
homomorphisms have the same degree (`Polynomial.Monic.natDegree_eq_of_map_eq`, for a nontrivial
target) and next-to-leading coefficients with the same image
(`Polynomial.Monic.map_nextCoeff_eq_of_map_eq`).

An injective ring homomorphism preserves the trailing degree
(`Polynomial.natTrailingDegree_map_eq_of_injective`).
-/

public section

namespace Polynomial

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T] {φ : R →+* S} {ψ : R →+* T}
  {p : R[X]}

/-- If `φ` and `ψ` send the same coefficients of `p` to zero, then `p.map φ` and `p.map ψ` have
the same degree. Only the coefficients up to `p.natDegree` need to be checked. -/
theorem degree_map_eq_of_map_coeff_eq_zero_iff
    (h : ∀ i ≤ p.natDegree, φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0) :
    (p.map φ).degree = (p.map ψ).degree := by
  have h' (i : ℕ) : φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0 :=
    (le_or_gt i p.natDegree).elim (h i) fun hi ↦ by simp [coeff_eq_zero_of_natDegree_lt hi]
  exact eq_of_forall_ge_iff fun n ↦ by simp only [degree_le_iff_coeff_zero, coeff_map, h']

/-- If `φ` and `ψ` send the same coefficients of `p` to zero, then `p.map φ` vanishes exactly
when `p.map ψ` does. Only the coefficients up to `p.natDegree` need to be checked. -/
theorem map_eq_zero_iff_of_map_coeff_eq_zero_iff
    (h : ∀ i ≤ p.natDegree, φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0) :
    p.map φ = 0 ↔ p.map ψ = 0 := by
  rw [← degree_eq_bot, ← degree_eq_bot, degree_map_eq_of_map_coeff_eq_zero_iff h]

/-- If `φ` and `ψ` send the same coefficients of `p` to zero, then `p.map φ` and `p.map ψ` have
the same `natDegree`. Only the coefficients up to `p.natDegree` need to be checked. -/
theorem natDegree_map_eq_of_map_coeff_eq_zero_iff
    (h : ∀ i ≤ p.natDegree, φ (p.coeff i) = 0 ↔ ψ (p.coeff i) = 0) :
    (p.map φ).natDegree = (p.map ψ).natDegree :=
  natDegree_eq_of_degree_eq (degree_map_eq_of_map_coeff_eq_zero_iff h)

/-- If `φ` sends every coefficient of `p` below the leading one to zero, then `p.map φ` is the
monomial `φ p.leadingCoeff * X ^ p.natDegree`. -/
theorem map_eq_C_mul_X_pow_of_map_coeff_eq_zero (h : ∀ i < p.natDegree, φ (p.coeff i) = 0) :
    p.map φ = C (φ p.leadingCoeff) * X ^ p.natDegree := by
  ext i
  rcases lt_trichotomy i p.natDegree with hi | rfl | hi
  · simp [h i hi, hi.ne]
  · simp
  · simp [coeff_eq_zero_of_natDegree_lt hi, hi.ne']

/-- If `φ` sends every coefficient of the monic polynomial `p` below the leading one to zero, then
`p.map φ = X ^ p.natDegree`. -/
theorem Monic.map_eq_X_pow_of_map_coeff_eq_zero (hp : p.Monic)
    (h : ∀ i < p.natDegree, φ (p.coeff i) = 0) : p.map φ = X ^ p.natDegree := by
  rw [map_eq_C_mul_X_pow_of_map_coeff_eq_zero h, hp.leadingCoeff, map_one, C_1, one_mul]

/-- If `φ` maps `p` to `X ^ n`, then `φ` sends every coefficient of `p` other than the `n`-th to
zero. For monic `p` and `n = p.natDegree`, this is the converse of
`Polynomial.Monic.map_eq_X_pow_of_map_coeff_eq_zero`. -/
theorem map_coeff_eq_zero_of_map_eq_X_pow {n i : ℕ} (hp : p.map φ = X ^ n) (hi : i ≠ n) :
    φ (p.coeff i) = 0 := by
  rw [← coeff_map, hp, coeff_X_pow, ite_eq_right hi]

/-- Mapping coefficients along an injective ring homomorphism preserves the trailing degree. -/
theorem natTrailingDegree_map_eq_of_injective (hφ : Function.Injective φ) (p : R[X]) :
    (p.map φ).natTrailingDegree = p.natTrailingDegree := by
  simp only [natTrailingDegree, trailingDegree, support_map_of_injective p hφ]

section Monic

variable {R' : Type*} [Semiring R'] {f : R →+* T} {g : R' →+* T} {q : R'[X]}

/-- Monic polynomials over `R` and `R'` with the same image under ring homomorphisms `f` and `g`
to a nontrivial semiring have the same degree. -/
theorem Monic.natDegree_eq_of_map_eq [Nontrivial T] (hp : p.Monic) (hq : q.Monic)
    (h : p.map f = q.map g) : p.natDegree = q.natDegree := by
  rw [← natDegree_map_eq_of_isUnit_leadingCoeff f (hp.leadingCoeff ▸ isUnit_one), h,
    natDegree_map_eq_of_isUnit_leadingCoeff g (hq.leadingCoeff ▸ isUnit_one)]

/-- Monic polynomials over `R` and `R'` with the same image under ring homomorphisms `f` and `g`
have next-to-leading coefficients with the same image. -/
theorem Monic.map_nextCoeff_eq_of_map_eq (hp : p.Monic) (hq : q.Monic)
    (h : p.map f = q.map g) : f p.nextCoeff = g q.nextCoeff := by
  nontriviality T
  rw [← nextCoeff_map_eq_of_isUnit_leadingCoeff f (hp.leadingCoeff ▸ isUnit_one), h,
    nextCoeff_map_eq_of_isUnit_leadingCoeff g (hq.leadingCoeff ▸ isUnit_one)]

end Monic

end Polynomial
