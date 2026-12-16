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

At the other extreme, a ring homomorphism sending every coefficient of a monic polynomial below
the leading one to zero maps it to `X ^ p.natDegree`
(`Polynomial.Monic.map_eq_X_pow_of_map_coeff_eq_zero`). Conversely, a ring homomorphism mapping
a polynomial to `X ^ n` sends every coefficient other than the `n`-th to zero
(`Polynomial.map_coeff_eq_zero_of_map_eq_X_pow`).

An injective ring homomorphism preserves the order of vanishing at zero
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

/-- If `φ` sends every coefficient of the monic polynomial `p` below the leading one to zero, then
`p.map φ = X ^ p.natDegree`. -/
theorem Monic.map_eq_X_pow_of_map_coeff_eq_zero (hp : p.Monic)
    (h : ∀ i < p.natDegree, φ (p.coeff i) = 0) : p.map φ = X ^ p.natDegree := by
  ext i
  rcases lt_trichotomy i p.natDegree with hi | rfl | hi
  · simp [h i hi, hi.ne]
  · simp [hp]
  · simp [coeff_eq_zero_of_natDegree_lt hi, hi.ne']

/-- If `φ` maps `p` to `X ^ n`, then `φ` sends every coefficient of `p` other than the `n`-th to
zero. For monic `p` and `n = p.natDegree`, this is the converse of
`Polynomial.Monic.map_eq_X_pow_of_map_coeff_eq_zero`. -/
theorem map_coeff_eq_zero_of_map_eq_X_pow {n i : ℕ} (hp : p.map φ = X ^ n) (hi : i ≠ n) :
    φ (p.coeff i) = 0 := by
  rw [← coeff_map, hp, coeff_X_pow, ite_eq_right hi]

/-- An injective ring homomorphism preserves `natTrailingDegree`. -/
theorem natTrailingDegree_map_eq_of_injective (hφ : Function.Injective φ) (p : R[X]) :
    (p.map φ).natTrailingDegree = p.natTrailingDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rw [natTrailingDegree_eq_support_min' hp,
    natTrailingDegree_eq_support_min' ((Polynomial.map_ne_zero_iff hφ).2 hp)]
  simp only [support_map_of_injective _ hφ]

end Polynomial
