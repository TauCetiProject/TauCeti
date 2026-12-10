/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Real.Sqrt
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Archimedean sizes of cyclotomic different generators

In a quadratic cyclotomic compositum the absolute different can have a generator of the
form `u · Φ′(ζ) · η`, with `u` a root of unity and `η` the quadratic different generator.
When the level grows without introducing new prime factors, the size of this expression
at each complex embedding is the tower factor times `√|η²|`, up to a multiplicative
error controlled by the base cyclotomic polynomial alone.

The factorization of the size follows `New.Parameters.exists_abs_log_le_and_apply_deltaE_eq`
in `grh/src/New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean (`72fead1`), using
`TauCeti.exists_pos_norm_eval_derivative_cyclotomic_mul` for the cyclotomic factor.

At an infinite place `v`, the same factorization holds whenever `v u = 1` and `v b = √d`
(`NumberField.InfinitePlace.exists_pos_apply_cyclotomic_different_generator_of_apply_eq`); in a
CM field this is the case for a correction `u` with `u · conj u = 1` and a square root `b` of
`-d`.
-/

public section

open Polynomial

namespace RingHom

/-- At a complex embedding, the norm of `u · Φ′_(n*m)(ζ) · η`, with `u` a root of unity
and `η² = D`, is `A · m · √|D|`. The positive factor `A` has absolute logarithm at most
`∑ |log ‖Φ′_n(w)‖|` over the primitive `n`th roots of unity. Here every prime divisor
of `m` divides `n`, and the image of `ζ` is primitive of order `n*m`. -/
theorem exists_pos_norm_apply_cyclotomic_different_eq {E : Type*} [Ring E] (σ : E →+* ℂ)
    {n m : ℕ} {D : ℤ} {u ζ η : E} (hn : n ≠ 0) (hsupport : m.primeFactors ⊆ n.primeFactors)
    (hu : IsOfFinOrder u) (hζ : IsPrimitiveRoot (σ ζ) (n * m)) (hη : η ^ 2 = (D : E)) :
    ∃ A : ℝ, 0 < A ∧
      ‖σ (u * (cyclotomic (n * m) E).derivative.eval ζ * η)‖ = A * m * √|(D : ℝ)| ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ,
        |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| := by
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨1, one_pos, by simp, by simp [Finset.sum_nonneg]⟩
  obtain ⟨A, hA, hder, hlog⟩ := TauCeti.exists_pos_norm_eval_derivative_cyclotomic_mul
    (mul_ne_zero hn hm) hsupport hζ
  obtain ⟨k, hk, huk⟩ := hu.exists_pow_eq_one
  have unorm : ‖σ u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by simpa using congrArg σ huk) hk.ne'
  have ηnorm : ‖σ η‖ = √|(D : ℝ)| := by
    have hsquare : ‖σ η‖ ^ 2 = |(D : ℝ)| := by
      have h := congrArg (fun x : E ↦ ‖σ x‖) hη
      simpa only [map_pow, norm_pow, map_intCast, Complex.norm_intCast] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsquare.trans (Real.sq_sqrt (abs_nonneg _)).symm)
  refine ⟨A, hA, ?_, hlog⟩
  have hmap : σ ((cyclotomic (n * m) E).derivative.eval ζ) =
      (cyclotomic (n * m) ℂ).derivative.eval (σ ζ) := by
    rw [← eval_map_apply, ← derivative_map, map_cyclotomic]
  simp only [map_mul, norm_mul, unorm, one_mul, ηnorm, hmap, hder, mul_comm (m : ℝ) A]

end RingHom

open NumberField.IsCMField

namespace NumberField.InfinitePlace

/-- At an infinite place `v` with `v u = 1` and `v b = √d`, the product of `u`, a cyclotomic
derivative at a primitive root of order `n * m`, and `b` has size `A * m * √d`. If `m`
introduces no new primes, the logarithmic size of `A` is bounded by the sum of absolute
logarithms of the derivative sizes at level `n`. -/
theorem exists_pos_apply_cyclotomic_different_generator_of_apply_eq {E : Type*} [Field E]
    (v : InfinitePlace E) {n m d : ℕ} {ζ u b : E} (hn : n ≠ 0)
    (hprimes : m.primeFactors ⊆ n.primeFactors) (hζ : IsPrimitiveRoot ζ (n * m))
    (hu : v u = 1) (hb : v b = √(d : ℝ)) :
    ∃ A : ℝ, 0 < A ∧
      v (u * (cyclotomic (n * m) E).derivative.eval ζ * b) = A * m * √(d : ℝ) ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ, |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| := by
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨1, one_pos, by simp, by simp [Finset.sum_nonneg]⟩
  have hder : v ((cyclotomic (n * m) E).derivative.eval ζ) =
      ‖(cyclotomic (n * m) ℂ).derivative.eval (v.embedding ζ)‖ := by
    rw [← norm_embedding_eq, ← eval_map_apply, ← derivative_map, map_cyclotomic]
  obtain ⟨A, hA, heq, hlog⟩ := TauCeti.exists_pos_norm_eval_derivative_cyclotomic_mul
    (mul_ne_zero hn hm) hprimes (hζ.map_of_injective v.embedding.injective)
  refine ⟨A, hA, ?_, hlog⟩
  simp only [map_mul, hu, one_mul, hder, heq, hb, mul_comm (m : ℝ) A]

/-- At an infinite place, a square root of `-d` has size `√d`. -/
theorem apply_eq_sqrt_of_sq_eq_neg_natCast {E : Type*} [Field E] (v : InfinitePlace E) {d : ℕ}
    {b : E} (hb : b ^ 2 = -(d : E)) : v b = √(d : ℝ) := by
  have hs : v b ^ 2 = (d : ℝ) := by
    rw [← map_pow, hb, ← norm_embedding_eq]
    simp
  rw [← hs, Real.sqrt_sq (apply_nonneg v b)]

/-- At an infinite place of a CM field, an element `u` with `u * conj u = 1` has size one. -/
theorem apply_eq_one_of_mul_complexConj_eq_one {E : Type*} [Field E] [CharZero E] [IsCMField E]
    [Algebra.IsIntegral ℚ E] (v : InfinitePlace E) {u : E} (hu : u * complexConj E u = 1) :
    v u = 1 := by
  have hu' : v u * v u = 1 := by simpa using congrArg v hu
  exact (sq_eq_sq₀ (apply_nonneg v u) zero_le_one).mp (by simpa [sq] using hu')

/-- At an infinite place of a CM field, the product of a norm-one correction, a cyclotomic
derivative at a primitive root of order `n * m`, and a square root of `-d` has size
`A * m * √d`. If `m` introduces no new primes, the logarithmic size of `A` is bounded by
the sum of absolute logarithms of the derivative sizes at level `n`. -/
theorem exists_pos_apply_cyclotomic_different_generator {E : Type*} [Field E] [CharZero E]
    [IsCMField E] [Algebra.IsIntegral ℚ E] (v : InfinitePlace E) {n m d : ℕ} {ζ u b : E}
    (hn : n ≠ 0) (hprimes : m.primeFactors ⊆ n.primeFactors)
    (hζ : IsPrimitiveRoot ζ (n * m)) (hu : u * complexConj E u = 1) (hb : b ^ 2 = -(d : E)) :
    ∃ A : ℝ, 0 < A ∧
      v (u * (cyclotomic (n * m) E).derivative.eval ζ * b) = A * m * √(d : ℝ) ∧
      |Real.log A| ≤ ∑ w ∈ primitiveRoots n ℂ, |Real.log ‖(cyclotomic n ℂ).derivative.eval w‖| :=
  v.exists_pos_apply_cyclotomic_different_generator_of_apply_eq hn hprimes hζ
    (v.apply_eq_one_of_mul_complexConj_eq_one hu) (v.apply_eq_sqrt_of_sq_eq_neg_natCast hb)

end NumberField.InfinitePlace
