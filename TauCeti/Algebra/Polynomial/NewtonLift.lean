/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Polynomial.Identities

/-!
# Newton iteration for lifting roots of separable polynomials

Given a commutative `K`-algebra `R`, a polynomial `P : K[X]` with a root `x : R`, and a
polynomial `g : K[X]` whose evaluation at `x` inverts `P'(x)`, the Newton map
`y ↦ aeval y (X - g * P)` converges quadratically to `x`: each step squares the difference
`y - x` up to a multiple in `R`, and after `n` steps `(y - x) ^ (2 ^ n)` divides the error.

When `P` is separable (`IsCoprime P (derivative P)`), a Bézout cofactor `g : K[X]` exists
directly over `K`, so the Newton iterates of an approximate root `t : T` stay inside any
`K`-algebra `T` mapping to `R` via `φ : T →ₐ[K] R`. Thus any approximation `φ t - x ∈ I`
modulo an ideal `I` of `R` (in particular `π ∣ φ t - x`) lifts to arbitrarily high powers
`I ^ m` (and `π ^ m`).

## Main results

* `TauCeti.Polynomial.sq_sub_dvd_aeval_sub`: single quadratic Newton step
  `(y - x) ^ 2 ∣ aeval y (X - g * P) - x`.
* `TauCeti.Polynomial.pow_two_pow_sub_dvd_iterate_aeval_sub`: `n`-fold Newton iteration
  `(y - x) ^ (2 ^ n) ∣ (fun z ↦ aeval z (X - g * P))^[n] y - x`.
* `TauCeti.Polynomial.iterate_aeval_sub_mem_ideal_pow_two_pow`: ideal-power convergence
  of the explicit Newton iterates.
* `TauCeti.Polynomial.exists_map_sub_mem_pow_two_pow_of_separable`: lifting an approximate
  root of a separable polynomial along `φ : T →ₐ[K] R` from `I` to `I ^ (2 ^ n)`.
* `TauCeti.Polynomial.exists_map_sub_mem_pow_of_separable`: lifting from `I` to `I ^ m`.
* `TauCeti.Polynomial.exists_pow_dvd_map_sub_of_separable`: element-divisibility specialization
  lifting `π ∣ φ t - x` to `π ^ m ∣ φ s - x`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/FixedRatios.lean`
(`exists_pow_dvd_sub_of_separable`), generalized from fields and principal divisibility to
commutative rings, ideals, and arbitrary algebra homomorphisms, with explicit Newton iterates.
-/

public section

namespace TauCeti.Polynomial

open _root_.Polynomial

section Explicit

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- **Single quadratic Newton step.** If `x` is a root of `P : K[X]` in `R` and
`aeval x g * aeval x (derivative P) = 1`, then `(y - x) ^ 2` divides
`aeval y (X - g * P) - x` for every `y : R`. -/
theorem sq_sub_dvd_aeval_sub {P g : K[X]} {x : R} (hx : aeval x P = 0)
    (hg : aeval x g * aeval x (derivative P) = 1) (y : R) :
    (y - x) ^ 2 ∣ aeval y (X - g * P) - x := by
  let F : K[X] := X - g * P
  have hF_x : eval x (F.map (algebraMap K R)) = x := by
    simp [F, eval_map_algebraMap, hx]
  have hF'_x : eval x (F.map (algebraMap K R)).derivative = 0 := by
    rw [derivative_map, eval_map_algebraMap]
    simp [F, hx, hg]
  have h_est := mul_dvd_eval_sub_eval_sub_mul (F.map (algebraMap K R))
    (d := y - x) (e := y - x) (t := x) (x := x) (x' := y) (by simp) dvd_rfl dvd_rfl
  rw [hF_x, hF'_x, zero_mul, sub_zero, ← sq, eval_map_algebraMap] at h_est
  exact h_est

/-- **Iterated quadratic Newton step.** Under the hypotheses of `sq_sub_dvd_aeval_sub`,
`(y - x) ^ (2 ^ n)` divides the `n`-th Newton iterate minus `x`. -/
theorem pow_two_pow_sub_dvd_iterate_aeval_sub {P g : K[X]} {x : R} (hx : aeval x P = 0)
    (hg : aeval x g * aeval x (derivative P) = 1) (y : R) (n : ℕ) :
    (y - x) ^ 2 ^ n ∣ (fun z ↦ aeval z (X - g * P))^[n] y - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact (pow_dvd_pow_of_dvd ih 2).trans (sq_sub_dvd_aeval_sub hx hg _)

/-- **Ideal-power convergence of Newton iterates.** If `y - x ∈ I`, then the `n`-th Newton
iterate lies within `I ^ (2 ^ n)` of `x`. -/
theorem iterate_aeval_sub_mem_ideal_pow_two_pow {P g : K[X]} {x y : R} (hx : aeval x P = 0)
    (hg : aeval x g * aeval x (derivative P) = 1) {I : Ideal R} (hy : y - x ∈ I) (n : ℕ) :
    (fun z ↦ aeval z (X - g * P))^[n] y - x ∈ I ^ 2 ^ n := by
  obtain ⟨r, hr⟩ := pow_two_pow_sub_dvd_iterate_aeval_sub hx hg y n
  rw [hr]
  exact Ideal.mul_mem_right r _ (Ideal.pow_mem_pow hy (2 ^ n))

end Explicit

section Separable

variable {K T R : Type*} [CommRing K] [CommRing T] [CommRing R] [Algebra K T] [Algebra K R]

/-- **Quadratic Newton lifting for separable polynomials.** If `P : K[X]` is separable, `x : R`
is a root of `P`, and `φ : T →ₐ[K] R` hits `x` modulo an ideal `I`, then `φ` hits `x` modulo
`I ^ (2 ^ n)` for every `n`. -/
theorem exists_map_sub_mem_pow_two_pow_of_separable (φ : T →ₐ[K] R) {P : K[X]} (hP : P.Separable)
    {x : R} (hx : aeval x P = 0) {I : Ideal R} {t : T} (ht : φ t - x ∈ I) (n : ℕ) :
    ∃ s : T, φ s - x ∈ I ^ 2 ^ n := by
  obtain ⟨f₀, g, hbez⟩ := hP
  have hg : aeval x g * aeval x (derivative P) = 1 := by
    have h := congrArg (aeval x) hbez
    simpa [hx] using h
  refine ⟨(fun z ↦ aeval z (X - g * P))^[n] t, ?_⟩
  have hcomm : Function.Semiconj φ (fun z ↦ aeval z (X - g * P)) (fun z ↦ aeval z (X - g * P)) :=
    fun z ↦ (aeval_algHom_apply φ z (X - g * P)).symm
  rw [hcomm.iterate_right n t]
  exact iterate_aeval_sub_mem_ideal_pow_two_pow hx hg ht n

/-- **Arbitrary ideal-power Newton lifting for separable polynomials.** If `P : K[X]` is
separable, `x : R` is a root of `P`, and `φ t - x ∈ I`, then for every `m : ℕ` there exists
`s : T` with `φ s - x ∈ I ^ m`. -/
theorem exists_map_sub_mem_pow_of_separable (φ : T →ₐ[K] R) {P : K[X]} (hP : P.Separable)
    {x : R} (hx : aeval x P = 0) {I : Ideal R} {t : T} (ht : φ t - x ∈ I) (m : ℕ) :
    ∃ s : T, φ s - x ∈ I ^ m :=
  (exists_map_sub_mem_pow_two_pow_of_separable φ hP hx ht m).imp fun _ hs ↦
    Ideal.pow_le_pow_right m.lt_two_pow_self.le hs

/-- **Element-divisibility Newton lifting for separable polynomials.** If `P : K[X]` is
separable, `x : R` is a root of `P`, and `π ∣ φ t - x`, then for every `m : ℕ` there exists
`s : T` with `π ^ m ∣ φ s - x`. -/
theorem exists_pow_dvd_map_sub_of_separable (φ : T →ₐ[K] R) {P : K[X]} (hP : P.Separable)
    {x π : R} (hx : aeval x P = 0) {t : T} (ht : π ∣ φ t - x) (m : ℕ) :
    ∃ s : T, π ^ m ∣ φ s - x := by
  have htI : φ t - x ∈ Ideal.span {π} := Ideal.mem_span_singleton.mpr ht
  obtain ⟨s, hs⟩ := exists_map_sub_mem_pow_of_separable φ hP hx htI m
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
  exact ⟨s, hs⟩

end Separable

end TauCeti.Polynomial
