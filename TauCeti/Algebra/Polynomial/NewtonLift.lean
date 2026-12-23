/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.Polynomial.Identities
import TauCeti.Algebra.Polynomial.IterateComp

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

* `TauCeti.Polynomial.sub_sq_dvd_aeval_sub`: single quadratic Newton step
  `(y - x) ^ 2 ∣ aeval y (X - g * P) - x`.
* `TauCeti.Polynomial.sub_pow_two_pow_dvd_iterate_aeval_sub`: `n`-fold Newton iteration
  `(y - x) ^ (2 ^ n) ∣ (fun z ↦ aeval z (X - g * P))^[n] y - x`.
* `TauCeti.Polynomial.iterate_aeval_sub_mem_ideal_pow_two_pow`: ideal-power convergence
  of the explicit Newton iterates.
* `AlgHom.exists_map_sub_mem_pow_of_separable`: lifting an approximate
  root of a separable polynomial along `φ : T →ₐ[K] R` from `I` to `I ^ m`.
* `AlgHom.exists_pow_dvd_map_sub_of_separable`: element-divisibility specialization
  lifting `π ∣ φ t - x` to `π ^ m ∣ φ s - x`.

* `AlgHom.exists_mem_pow_dvd_map_sub_of_separable`: lift a separable root into a subalgebra
  modulo all powers when an initial lift exists after applying the residue map.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/FixedRatios.lean`
(`exists_pow_dvd_sub_of_separable`), generalized from fields and principal divisibility to
commutative rings, ideals, and arbitrary algebra homomorphisms, with explicit Newton iterates.

The residue-lifting statement follows
`New.Lift.Chart.IsChartOf.exists_mem_bicommutant_xi_pow_dvd_sub` in the same file of the community
Riemann Hypothesis repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.Polynomial

open _root_.Polynomial

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- **Single quadratic Newton step.** If `x` is a root of `P : K[X]` in `R` and
`aeval x g * aeval x (derivative P) = 1`, then `(y - x) ^ 2` divides
`aeval y (X - g * P) - x` for every `y : R`. -/
theorem sub_sq_dvd_aeval_sub {P g : K[X]} {x : R} (hx : aeval x P = 0)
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

/-- **Iterated quadratic Newton step.** Under the hypotheses of `sub_sq_dvd_aeval_sub`,
`(y - x) ^ (2 ^ n)` divides the `n`-th Newton iterate minus `x`. -/
theorem sub_pow_two_pow_dvd_iterate_aeval_sub {P g : K[X]} {x : R} (hx : aeval x P = 0)
    (hg : aeval x g * aeval x (derivative P) = 1) (y : R) (n : ℕ) :
    (y - x) ^ 2 ^ n ∣ (fun z ↦ aeval z (X - g * P))^[n] y - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact (pow_dvd_pow_of_dvd ih 2).trans (sub_sq_dvd_aeval_sub hx hg _)

/-- **Ideal-power convergence of Newton iterates.** If `y - x ∈ I`, then the `n`-th Newton
iterate lies within `I ^ (2 ^ n)` of `x`. -/
theorem iterate_aeval_sub_mem_ideal_pow_two_pow {P g : K[X]} {x y : R} (hx : aeval x P = 0)
    (hg : aeval x g * aeval x (derivative P) = 1) {I : Ideal R} (hy : y - x ∈ I) (n : ℕ) :
    (fun z ↦ aeval z (X - g * P))^[n] y - x ∈ I ^ 2 ^ n := by
  obtain ⟨r, hr⟩ := sub_pow_two_pow_dvd_iterate_aeval_sub hx hg y n
  rw [hr]
  exact Ideal.mul_mem_right r _ (Ideal.pow_mem_pow hy (2 ^ n))

end TauCeti.Polynomial

namespace AlgHom

open Polynomial

variable {K T R : Type*} [CommRing K] [CommRing T] [CommRing R] [Algebra K T] [Algebra K R]

/-- **Arbitrary ideal-power Newton lifting for separable polynomials.** If `P : K[X]` is
separable, `x : R` is a root of `P`, and `φ t - x ∈ I`, then for every `m : ℕ` there exists
`s : T` with `φ s - x ∈ I ^ m`. -/
theorem exists_map_sub_mem_pow_of_separable (φ : T →ₐ[K] R) {P : K[X]} (hP : P.Separable)
    {x : R} (hx : aeval x P = 0) {I : Ideal R} {t : T} (ht : φ t - x ∈ I) (m : ℕ) :
    ∃ s : T, φ s - x ∈ I ^ m := by
  obtain ⟨f₀, g, hbez⟩ := hP
  have hg : aeval x g * aeval x (derivative P) = 1 := by
    have h := congrArg (aeval x) hbez
    simpa [hx] using h
  refine ⟨(fun z ↦ aeval z (X - g * P))^[m] t, ?_⟩
  rw [Polynomial.algHom_iterate_aeval φ m t]
  exact Ideal.pow_le_pow_right m.lt_two_pow_self.le
    (TauCeti.Polynomial.iterate_aeval_sub_mem_ideal_pow_two_pow hx hg ht m)

/-- **Element-divisibility Newton lifting for separable polynomials.** If `P : K[X]` is
separable, `x : R` is a root of `P`, and `π ∣ φ t - x`, then for every `m : ℕ` there exists
`s : T` with `π ^ m ∣ φ s - x`. -/
theorem exists_pow_dvd_map_sub_of_separable (φ : T →ₐ[K] R) {P : K[X]} (hP : P.Separable)
    {x π : R} (hx : aeval x P = 0) {t : T} (ht : π ∣ φ t - x) (m : ℕ) :
    ∃ s : T, π ^ m ∣ φ s - x := by
  have htI : φ t - x ∈ Ideal.span {π} := Ideal.mem_span_singleton.mpr ht
  obtain ⟨s, hs⟩ := φ.exists_map_sub_mem_pow_of_separable hP hx htI m
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
  exact ⟨s, hs⟩

/-- If the image of a separable root under `res` comes from `T` and `ξ` divides every element
of the kernel of `res`, then the root can be lifted from `T` modulo every power of `ξ`. -/
theorem exists_mem_pow_dvd_map_sub_of_separable {F A D C : Type*}
    [CommRing F] [CommRing A] [Algebra F A] [CommRing D] [Algebra F D] [CommRing C]
    (i : A →ₐ[F] D) (res : D →+* C) {ξ : D} (hres : ∀ x, res x = 0 → ξ ∣ x)
    (T : Subalgebra F A) {P : F[X]} (hP : P.Separable) {x : D} (hx : aeval x P = 0)
    (hlift : res x ∈ Set.range (fun t : T ↦ res (i t))) (m : ℕ) :
    ∃ t ∈ T, ξ ^ m ∣ i t - x := by
  obtain ⟨t, ht⟩ := hlift
  have htξ : ξ ∣ (i.comp T.val) t - x := by
    apply hres
    rwa [AlgHom.comp_apply, map_sub, sub_eq_zero]
  obtain ⟨s, hs⟩ := (i.comp T.val).exists_pow_dvd_map_sub_of_separable hP hx htξ m
  exact ⟨s, s.property, hs⟩

end AlgHom
