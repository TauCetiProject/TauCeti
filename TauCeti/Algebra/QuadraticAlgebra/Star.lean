/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.QuadraticAlgebra.Basic

import Mathlib.Tactic.LinearCombination

/-!
# The quadratic involution as an algebra automorphism

The quadratic involution `star` of `QuadraticAlgebra R a b`, sending `x + yω` to
`(x + by) - yω`, fixes `R`. Mathlib bundles it as the `R`-algebra automorphism
`QuadraticAlgebra.starAlgEquiv`. This file records that it sends `ω` to `b - ω`, that the bundled
automorphism is its own inverse, that it commutes with evaluating polynomials over `R`, so that
the roots of such a polynomial are closed under conjugation, and that two `R`-algebra maps from
`QuadraticAlgebra R a b` into a commutative `R`-algebra without zero divisors agree up to
conjugation.

## Main results

* `QuadraticAlgebra.star_algebraMap`: conjugation fixes the scalars of `R`.
* `QuadraticAlgebra.star_omega`: `star ω = b - ω`.
* `QuadraticAlgebra.aeval_star`: `p(star z) = star (p(z))` for a polynomial `p` over `R`.
* `QuadraticAlgebra.star_mem_aroots`: the roots of a polynomial over `R` are closed under
  conjugation.
* `QuadraticAlgebra.dvd_iff_norm_dvd`: if the norm of `z` is regular, then `z` divides `x` exactly
  when the norm of `z` divides both coordinates of `x * star z`.
* `AlgHom.eq_or_eq_comp_starAlgEquiv`: two `R`-algebra maps from `QuadraticAlgebra R a b` into a
  commutative `R`-algebra without zero divisors agree, or agree after precomposing one of them
  with conjugation.
* `AlgHom.eq_id_or_eq_starAlgEquiv`: when `QuadraticAlgebra R a b` has no zero divisors (for
  instance the quadratic field `K(√r)` over a field `K`, for `r` not a square), the identity and
  conjugation are its only `R`-algebra endomorphisms.
-/

public section

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- Conjugation fixes the scalars of `R`. -/
@[simp] theorem star_algebraMap (r : R) :
    star (algebraMap R (QuadraticAlgebra R a b) r) = algebraMap R _ r :=
  starAlgEquiv.commutes r

/-- Conjugation sends the generator `ω` to the conjugate root `b - ω` of `X ^ 2 - b X - a`, which
may coincide with `ω`. -/
@[simp] theorem star_omega : star (ω : QuadraticAlgebra R a b) = algebraMap R _ b - ω := by
  rw [star_eq, trace_omega]

/-- **Divisibility in a quadratic algebra.** If the norm of `z` is regular, then `z` divides `x`
exactly when the norm of `z` divides both coordinates of `x * star z`. -/
theorem dvd_iff_norm_dvd {z x : QuadraticAlgebra R a b} (hz : IsRegular (norm z)) :
    z ∣ x ↔ norm z ∣ (x * star z).re ∧ norm z ∣ (x * star z).im := by
  rw [← algebraMap_dvd_iff, algebraMap_norm_eq_mul_star]
  refine ⟨fun h ↦ mul_dvd_mul_right h _, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  have h : norm z • x = norm z • (z * c) := by
    rw [Algebra.smul_def, Algebra.smul_def, algebraMap_norm_eq_mul_star]
    linear_combination z * hc
  exact QuadraticAlgebra.ext (hz.left (by simpa using congrArg re h))
    (hz.left (by simpa using congrArg im h))

/-- The quadratic involution as an algebra automorphism is its own inverse. -/
@[simp] theorem starAlgEquiv_symm :
    (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _).symm = starAlgEquiv :=
  AlgEquiv.ext fun _ ↦ by simp

open Polynomial in
/-- Conjugation commutes with evaluating a polynomial with coefficients in `R`. -/
theorem aeval_star (z : QuadraticAlgebra R a b) (p : R[X]) :
    aeval (star z) p = star (aeval z p) := by
  rw [← starAlgEquiv_apply, aeval_algHom_apply, starAlgEquiv_apply]

open Polynomial in
/-- The roots in `QuadraticAlgebra R a b` of a polynomial with coefficients in `R` are closed
under conjugation. -/
theorem star_mem_aroots [IsDomain (QuadraticAlgebra R a b)] {p : R[X]}
    {z : QuadraticAlgebra R a b} (hz : z ∈ p.aroots (QuadraticAlgebra R a b)) :
    star z ∈ p.aroots (QuadraticAlgebra R a b) := by
  rw [mem_aroots'] at hz ⊢
  exact ⟨hz.1, by rw [aeval_star, hz.2, star_zero]⟩

end QuadraticAlgebra

namespace AlgHom

open QuadraticAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- Two `R`-algebra maps from `QuadraticAlgebra R a b` into a commutative `R`-algebra without
zero divisors are equal, or equal after precomposing one of them with conjugation. -/
theorem eq_or_eq_comp_starAlgEquiv {B : Type*} [CommRing B]
    [Algebra R B] [NoZeroDivisors B] (f g : QuadraticAlgebra R a b →ₐ[R] B) :
    f = g ∨ f = g.comp (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _).toAlgHom := by
  -- `f ω` and `g ω` are both roots of `X ^ 2 - b X - a`.
  have root (k : QuadraticAlgebra R a b →ₐ[R] B) :
      k ω * k ω = algebraMap R B a + algebraMap R B b * k ω := by
    rw [← map_mul, omega_mul_omega_eq_algebraMap, map_add, map_mul, AlgHom.commutes,
      AlgHom.commutes]
  have h : (f ω - g ω) * (f ω - g (star ω)) = 0 := by
    rw [star_omega, map_sub, AlgHom.commutes]
    linear_combination root f - root g
  rcases mul_eq_zero.mp h with h | h
  · exact .inl (algHom_ext (sub_eq_zero.mp h))
  · exact .inr (algHom_ext (by simpa using sub_eq_zero.mp h))

/-- If `QuadraticAlgebra R a b` has no zero divisors, an `R`-algebra endomorphism of it is the
identity or conjugation. -/
theorem eq_id_or_eq_starAlgEquiv [NoZeroDivisors (QuadraticAlgebra R a b)]
    (f : QuadraticAlgebra R a b →ₐ[R] QuadraticAlgebra R a b) :
    f = AlgHom.id R _ ∨ f = (starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] _).toAlgHom := by
  simpa only [AlgHom.id_comp] using
    f.eq_or_eq_comp_starAlgEquiv (AlgHom.id R _)

end AlgHom
