/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The coefficient of `zʳ` in a polynomial in `z⁻¹` times a power series in `z`

Let `A` be an `R`-algebra. A polynomial `G = ∑ⱼ Gⱼ uʲ ∈ A[u]`, read in the variable `u = z⁻¹`, times
a formal power series `∑ₘ gₘ zᵐ` has a well-defined coefficient of `zʳ`, the finite sum
`∑ⱼ g_(r + j) Gⱼ`. This file packages it as an `R`-linear map `A[u] → A`. Plethystic constructions
such as the creation operators of Carlsson–Mellit take this coefficient of a substitution
`F[X + A/z]` against a generating series such as `Exp[zX]`.

For a commutative ring `A = R` and `r = 0` this is the Riesz functional `X ^ k ↦ g k` of
`TauCeti.rieszFunctional` (in the Hankel-matrix file), with the factors commuted. Here `A` may be
noncommutative, the scalars `R` are separate from `A`, and the shift `r` is built in, as the
creation operators need `R`-linear maps on `Λ_R[u]` for every `r`.

## Main definitions

* `TauCeti.Polynomial.coeffMulSeries R g r`: the map `G ↦ ∑ⱼ g_(r + j) Gⱼ`.

## Main results

* `TauCeti.Polynomial.coeffMulSeries_monomial`: `G uʲ ↦ g_(r + j) G`.
* `TauCeti.Polynomial.map_coeffMulSeries`: compatibility with ring homomorphisms of the
  coefficients.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- **The coefficient of `zʳ` in `G(z⁻¹) ∑ₘ gₘ zᵐ`**: the `R`-linear map sending a polynomial
`G = ∑ⱼ Gⱼ uʲ` to `∑ⱼ g_(r + j) Gⱼ`, that is, sending `G uʲ` to `g_(r + j) G`. -/
noncomputable def coeffMulSeries (g : ℕ → A) (r : ℕ) : A[X] →ₗ[R] A :=
  lsum fun j => LinearMap.mulLeft R (g (r + j))

variable {R}

/-- The coefficient of `zʳ` in `G(z⁻¹) ∑ₘ gₘ zᵐ` is the sum of `g_(r + j) Gⱼ` over the support
of `G`. -/
theorem coeffMulSeries_apply (g : ℕ → A) (r : ℕ) (G : A[X]) :
    coeffMulSeries R g r G = G.sum fun j x => g (r + j) * x :=
  lsum_apply _ _

/-- **The coefficient against a monomial**: `G uʲ ↦ g_(r + j) G`. -/
@[simp]
theorem coeffMulSeries_monomial (g : ℕ → A) (r j : ℕ) (x : A) :
    coeffMulSeries R g r (monomial j x) = g (r + j) * x := by
  rw [coeffMulSeries_apply, sum_monomial_index (f := fun j x => g (r + j) * x) _ (mul_zero _)]

/-- **The coefficient against `C x * uʲ`** is `g_(r + j) x`. -/
@[simp]
theorem coeffMulSeries_C_mul_X_pow (g : ℕ → A) (r j : ℕ) (x : A) :
    coeffMulSeries R g r (C x * X ^ j) = g (r + j) * x := by
  rw [C_mul_X_pow_eq_monomial, coeffMulSeries_monomial]

/-- **Compatibility with ring homomorphisms**: applying `φ` to the coefficient of `zʳ` is taking
the coefficient of `zʳ` after applying `φ` to the coefficients of `G` and of the series. The
ring of scalars `S` of the target does not occur on the left, so it is explicit. -/
theorem map_coeffMulSeries (S : Type*) {B : Type*} [CommSemiring S] [Semiring B] [Algebra S B]
    (φ : A →+* B) (g : ℕ → A) (r : ℕ) (G : A[X]) :
    φ (coeffMulSeries R g r G) = coeffMulSeries S (fun m => φ (g m)) r (G.map φ) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial j x => simp

end TauCeti.Polynomial
