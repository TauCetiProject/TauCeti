/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.DualNumber.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues
import TauCeti.RingTheory.Polynomial.Jacobi.Recurrence
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence

/-!
# The Jacobi polynomials with parameters `0, 0` are the Legendre polynomials

The Jacobi polynomial `Pₙ^{(0,0)}` is the Legendre polynomial `Pₙ`. Mathlib has the Legendre
polynomials as the shifted Legendre polynomials `P*ₙ` on `[0, 1]`, with `Pₙ(x) = P*ₙ((1 - x)/2)`.
This file proves `Pₙ^{(0,0)}(x) = P*ₙ((1 - x)/2)` as an identity of polynomials over every
commutative `ℚ`-algebra. Over `ℝ` it compares the Rodrigues formula of the Jacobi polynomials
(`Polynomial.jacobi_rodrigues`) with Rodrigues' formula `(d/dx)ⁿ (x² - 1)ⁿ = 2ⁿ n! Pₙ(x)`
(`Polynomial.iterate_derivative_X_sq_sub_one_pow`); both sides have rational coefficients, so the
identity descends to `ℚ` and from there maps to every `ℚ`-algebra (`Polynomial.map_jacobi`).

## Main results

* `Polynomial.jacobi_zero_zero_succ_succ`: Bonnet's recurrence for the Legendre polynomials.
* `Polynomial.one_sub_X_sq_mul_derivative_jacobi_zero_zero`,
  `Polynomial.derivative_jacobi_zero_zero_succ` and
  `Polynomial.two_mul_iterate_derivative_jacobi_zero_zero_succ`: relations between the
  derivatives of consecutive Legendre polynomials.

* `Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp`: `Pₙ^{(0,0)} = P*ₙ((1 - X)/2)`.
* `Polynomial.shiftedLegendre_map_eq_jacobi_comp`: `P*ₙ = Pₙ^{(0,0)}(1 - 2X)`.
* `Polynomial.aeval_one_sub_div_two_shiftedLegendre`: `P*ₙ((1 - y)/2) = Pₙ^{(0,0)}(y)`,
  at a point `y` of a field of characteristic zero.
* `Polynomial.shiftedLegendre_succ_succ`: Bonnet's recurrence for the shifted Legendre
  polynomials, `(n + 2) P*ₙ₊₂ = (2n + 3) (1 - 2X) P*ₙ₊₁ - (n + 1) P*ₙ`, from the three-term
  recurrence of the Jacobi polynomials.
* `TauCeti.legP_succ_succ`: Bonnet's recurrence for the Legendre polynomials
  `Pₙ(z) = P*ₙ((1 - z)/2)` at `z` in a field in which `2 ≠ 0`.
* `TauCeti.eval_gegenbauer_one_div_two`: `Cₙ^{(1/2)}(z) = Pₙ(z)`, the Legendre polynomials as
  Gegenbauer polynomials.
* `TauCeti.shiftedLegendre_christoffelDarboux`: the weighted kernel identity for the shifted
  Legendre polynomials, evaluated in any commutative ring.
* `TauCeti.shiftedLegendre_christoffelDarboux_confluent`: the diagonal identity in Wronskian form.
* `Complex.ofReal_legP`: at a real argument the complex Legendre polynomial is the real
  polynomial evaluation coerced to `ℂ`.

## References

* NIST Digital Library of Mathematical Functions, Table 18.3.1 and equations 18.5.5, 18.7.9, 18.9.1,
  18.9.2.
-/

public section

open scoped Nat

namespace Polynomial

/-- The real case of `Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp`, by comparing two
Rodrigues formulas on `(-1, 1)`. -/
private lemma jacobi_zero_zero_eq_shiftedLegendre_comp_real (n : ℕ) :
    jacobi (0 : ℝ) 0 n =
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2) * (1 - X)) := by
  -- `(1 - t)ⁿ (1 + t)ⁿ = (-1)ⁿ (t² - 1)ⁿ`, the function differentiated in the Rodrigues formula
  have hfun : (fun t : ℝ ↦ (1 - t) ^ ((n : ℝ) + 0) * (1 + t) ^ ((n : ℝ) + 0)) =
      fun t ↦ (C ((-1 : ℝ) ^ n) * (X ^ 2 - 1) ^ n).eval t := by
    funext t
    simp only [add_zero, Real.rpow_natCast, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
      eval_one, ← mul_pow]
    congr 1
    ring
  have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono
    fun x hx ↦ ?_)
  rw [Set.mem_ofPred_eq, jacobi_rodrigues 0 0 n hx.1 hx.2, hfun, Polynomial.iteratedDeriv,
    iterate_derivative_C_mul, iterate_derivative_X_sq_sub_one_pow, invOf_eq_inv, ← one_div]
  simp only [neg_zero, Real.rpow_zero, mul_one, eval_mul, eval_C]
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  generalize ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2) * (1 - X)) = P
  field_simp
  linear_combination P.eval x * h1

/-- **Legendre polynomials as Jacobi polynomials.** Over every commutative `ℚ`-algebra the Jacobi
polynomial `Pₙ^{(0,0)}` is the Legendre polynomial `Pₙ(x) = P*ₙ((1 - x)/2)`, where `P*ₙ` is
Mathlib's shifted Legendre polynomial on `[0, 1]`. -/
theorem jacobi_zero_zero_eq_shiftedLegendre_comp {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    jacobi (0 : R) 0 n = ((shiftedLegendre n).map (Int.castRingHom R)).comp
      (C (algebraMap ℚ R (1 / 2)) * (1 - X)) := by
  -- Both sides have rational coefficients: compare them over `ℚ` inside `ℝ`, then map to `R`.
  have hℚ : jacobi (0 : ℚ) 0 n =
      ((shiftedLegendre n).map (Int.castRingHom ℚ)).comp (C (1 / 2) * (1 - X)) := by
    refine map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective ?_
    simpa [Polynomial.map_comp, Polynomial.map_map, RingHom.eq_intCast'] using
      jacobi_zero_zero_eq_shiftedLegendre_comp_real n
  have h := congrArg (Polynomial.map (algebraMap ℚ R)) hℚ
  rw [map_jacobi, map_zero, Polynomial.map_comp, Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ R).comp (Int.castRingHom ℚ)) (Int.castRingHom R)] at h
  simpa only [Polynomial.map_mul, map_C, Polynomial.map_sub, Polynomial.map_one, map_X] using h

/-- Over every commutative `ℚ`-algebra the shifted Legendre polynomial is the Jacobi polynomial
with parameters `0, 0`, composed with `1 - 2X`. -/
theorem shiftedLegendre_map_eq_jacobi_comp {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (shiftedLegendre n).map (Int.castRingHom R) = (jacobi (0 : R) 0 n).comp (1 - 2 * X) := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp, comp_assoc]
  have hcomp : (C (algebraMap ℚ R (1 / 2)) * (1 - X)).comp (1 - 2 * X) = X := by
    simp only [mul_comp, C_comp, sub_comp, one_comp, X_comp]
    have hsub : (1 : R[X]) - (1 - 2 * X) = C (algebraMap ℚ R 2) * X := by
      simp only [map_ofNat]; ring
    rw [hsub, ← mul_assoc, ← C_mul, ← map_mul]
    norm_num
  rw [hcomp, comp_X]

/-- The Legendre polynomial `Pₙ(y) = P*ₙ((1 − y)/2)` is the Jacobi polynomial `Pₙ^{(0,0)}`,
evaluated at a point `y` of a field of characteristic zero. -/
theorem aeval_one_sub_div_two_shiftedLegendre {K : Type*} [Field K] [CharZero K] (n : ℕ) (y : K) :
    aeval ((1 - y) / 2) (shiftedLegendre n) = (jacobi (0 : K) 0 n).eval y := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp, aeval_def, eval₂_eq_eval_map,
    algebraMap_int_eq]
  congr 1
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, map_div₀, map_one, map_ofNat]
  ring

/-- **Bonnet's recurrence** for the shifted Legendre polynomials
(DLMF 18.9.1, 18.9.2 at `α = β = 0`, in the variable `(1 - x)/2`):
`(n + 2) P*ₙ₊₂ = (2n + 3) (1 - 2X) P*ₙ₊₁ - (n + 1) P*ₙ`. -/
theorem shiftedLegendre_succ_succ (n : ℕ) :
    ((n : ℤ[X]) + 2) * shiftedLegendre (n + 2) =
      (2 * (n : ℤ[X]) + 3) * (1 - 2 * X) * shiftedLegendre (n + 1) -
        ((n : ℤ[X]) + 1) * shiftedLegendre n := by
  refine map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
  have hJ := congrArg (fun p => p.comp (1 - 2 * X)) (jacobi_succ_succ (0 : ℝ) 0 n)
  simp only [sub_comp, mul_comp, add_comp, C_comp, X_comp,
    ← shiftedLegendre_map_eq_jacobi_comp] at hJ
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast,
    Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X]
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_zero, map_one, add_zero,
    zero_pow two_ne_zero, sub_zero] at hJ
  have hne : (4 * ((n : ℝ[X]) + 1) * ((n : ℝ[X]) + 2)) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * (n + 1) * (n + 2) : ℕ) ≠ 0)
  refine mul_left_cancel₀ hne ?_
  linear_combination hJ

/-- Bonnet's three-term recurrence for the Legendre polynomials over every commutative
`ℚ`-algebra. -/
theorem jacobi_zero_zero_succ_succ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    ((n : R[X]) + 2) * jacobi (0 : R) 0 (n + 2) =
      (2 * (n : R[X]) + 3) * X * jacobi (0 : R) 0 (n + 1) -
        ((n : R[X]) + 1) * jacobi (0 : R) 0 n := by
  have hℚ : ((n : ℚ[X]) + 2) * jacobi (0 : ℚ) 0 (n + 2) =
      (2 * (n : ℚ[X]) + 3) * X * jacobi (0 : ℚ) 0 (n + 1) -
        ((n : ℚ[X]) + 1) * jacobi (0 : ℚ) 0 n := by
    have h := jacobi_succ_succ (0 : ℚ) 0 n
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_zero, map_one, add_zero,
      zero_pow two_ne_zero, sub_zero] at h
    have hne : (4 * ((n : ℚ[X]) + 1) * ((n : ℚ[X]) + 2)) ≠ 0 := by
      exact_mod_cast (by positivity : (4 * (n + 1) * (n + 2) : ℕ) ≠ 0)
    refine mul_left_cancel₀ hne ?_
    linear_combination h
  have h := congrArg (Polynomial.map (algebraMap ℚ R)) hℚ
  simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_natCast, Polynomial.map_ofNat, map_X, map_jacobi,
    map_zero] using h

/-- The Legendre polynomial of degree `1` is `X`. -/
@[simp]
theorem jacobi_zero_zero_one {R : Type*} [CommRing R] [Algebra ℚ R] : jacobi (0 : R) 0 1 = X := by
  rw [jacobi_one, Algebra.smul_def]
  have h2 : (2 : R[X]) * algebraMap ℚ R[X] (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R[X]) 2, ← map_mul]
    norm_num
  simp only [zero_add, add_zero, map_one, map_ofNat]
  linear_combination (X - 1) * h2

private theorem jacobi_zero_zero_derivative_relations (n : ℕ) :
    (1 - X ^ 2) * derivative (jacobi (0 : ℚ) 0 n) =
        ((n : ℚ[X]) + 1) * (X * jacobi (0 : ℚ) 0 n - jacobi (0 : ℚ) 0 (n + 1)) ∧
      derivative (jacobi (0 : ℚ) 0 (n + 1)) =
        X * derivative (jacobi (0 : ℚ) 0 n) + ((n : ℚ[X]) + 1) * jacobi (0 : ℚ) 0 n := by
  induction n with
  | zero =>
    simp only [zero_add, jacobi_zero, jacobi_zero_zero_one, derivative_one, derivative_X,
      Nat.cast_zero, mul_zero]
    constructor <;> ring
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have hR := jacobi_zero_zero_succ_succ (R := ℚ) n
    have hn2 : ((n : ℚ[X]) + 2) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval (0 : ℚ)) h
      simp only [eval_add, eval_natCast, eval_ofNat, eval_zero] at this
      linarith [Nat.cast_nonneg (α := ℚ) n]
    have hX : (1 - X ^ 2 : ℚ[X]) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval (0 : ℚ)) h
      simp at this
    have hD : (1 - X ^ 2) * derivative (jacobi (0 : ℚ) 0 (n + 1)) =
        ((n : ℚ[X]) + 1) * (jacobi (0 : ℚ) 0 n - X * jacobi (0 : ℚ) 0 (n + 1)) := by
      rw [hB]
      linear_combination X * hA
    have hE : X * derivative (jacobi (0 : ℚ) 0 (n + 1)) - derivative (jacobi (0 : ℚ) 0 n) =
        ((n : ℚ[X]) + 1) * jacobi (0 : ℚ) 0 (n + 1) := by
      apply mul_left_cancel₀ hX
      linear_combination X * hD - hA
    have hdR := congrArg derivative hR
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X,
      derivative_natCast, derivative_ofNat, derivative_one, zero_mul, mul_zero, zero_add, add_zero,
      mul_one] at hdR
    constructor
    · apply mul_left_cancel₀ hn2
      simp only [Nat.cast_succ]
      linear_combination ((n : ℚ[X]) + 2) * hD + ((n : ℚ[X]) + 2) * hR
    · apply mul_left_cancel₀ hn2
      simp only [Nat.cast_succ]
      linear_combination hdR + ((n : ℚ[X]) + 1) * hE

/-- The identity `(1 - X ^ 2) Pₙ′ = (n + 1) (X Pₙ - Pₙ₊₁)` for the Legendre polynomials. -/
theorem one_sub_X_sq_mul_derivative_jacobi_zero_zero
    {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (1 - X ^ 2) * derivative (jacobi (0 : R) 0 n) =
      ((n : R[X]) + 1) * (X * jacobi (0 : R) 0 n - jacobi (0 : R) 0 (n + 1)) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ R))
    (jacobi_zero_zero_derivative_relations n).1
  simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_natCast, Polynomial.map_ofNat, map_X, map_jacobi,
    map_zero, ← derivative_map] using h

/-- The derivative of the next Legendre polynomial: `Pₙ₊₁′ = X Pₙ′ + (n + 1) Pₙ`. -/
theorem derivative_jacobi_zero_zero_succ
    {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    derivative (jacobi (0 : R) 0 (n + 1)) =
      X * derivative (jacobi (0 : R) 0 n) + ((n : R[X]) + 1) * jacobi (0 : R) 0 n := by
  have h := congrArg (Polynomial.map (algebraMap ℚ R))
    (jacobi_zero_zero_derivative_relations n).2
  simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_natCast, Polynomial.map_ofNat, map_X, map_jacobi,
    map_zero, ← derivative_map] using h

/-- The higher derivatives of consecutive Legendre polynomials: `2 (n + 1) Pₙ₊₁⁽ᵏ⁺¹⁾` equals
`2 (n + k + 2) X Pₙ⁽ᵏ⁺¹⁾ + (n + k + 2) (n + k + 1) Pₙ⁽ᵏ⁾ - (1 - X²) Pₙ⁽ᵏ⁺²⁾`. -/
theorem two_mul_iterate_derivative_jacobi_zero_zero_succ
    {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    2 * ((n : R[X]) + 1) * derivative^[k + 1] (jacobi (0 : R) 0 (n + 1)) =
      2 * ((n : R[X]) + (k : R[X]) + 2) * X * derivative^[k + 1] (jacobi (0 : R) 0 n) +
        ((n : R[X]) + (k : R[X]) + 2) * ((n : R[X]) + (k : R[X]) + 1) *
          derivative^[k] (jacobi (0 : R) 0 n) -
        (1 - X ^ 2) * derivative^[k + 2] (jacobi (0 : R) 0 n) := by
  induction k with
  | zero =>
    have hA := one_sub_X_sq_mul_derivative_jacobi_zero_zero (R := R) n
    have hB := derivative_jacobi_zero_zero_succ (R := R) n
    have hd := congrArg derivative hA
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow, derivative_X,
      derivative_natCast, derivative_one, zero_mul, zero_add, add_zero,
      one_mul, mul_one, Nat.cast_ofNat] at hd
    simp only [zero_add, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      Nat.cast_zero, add_zero]
    rw [C_ofNat] at hd
    linear_combination hd + ((n : R[X]) + 1) * hB
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow, derivative_X,
      derivative_natCast, derivative_ofNat, derivative_one, zero_mul, mul_zero, zero_add, add_zero,
      mul_one, Nat.cast_ofNat] at hd
    simp only [Function.iterate_succ_apply'] at hd ⊢
    push_cast
    rw [C_ofNat] at hd
    linear_combination hd

end Polynomial

namespace Complex

open Polynomial

/-- At a real argument the Legendre polynomial is the real polynomial evaluation. -/
@[simp, norm_cast]
theorem ofReal_legP (n : ℕ) (x : ℝ) :
    ((((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) : ℝ) : ℂ) =
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) := by
  rw [show Int.castRingHom ℂ = ofRealHom.comp (Int.castRingHom ℝ) from RingHom.ext_int _ _,
    ← Polynomial.map_map, show (1 - (x : ℂ)) / 2 = ofRealHom ((1 - x) / 2) by simp,
    Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]

end Complex

namespace TauCeti

open Polynomial

/-- Bonnet's recurrence for shifted Legendre polynomials evaluated in any ring, not necessarily
commutative. -/
theorem shiftedLegendre_eval₂_succ_succ {R : Type*} [Ring R] (n : ℕ) (u : R) :
    (n + 2 : R) * (shiftedLegendre (n + 2)).eval₂ (Int.castRingHom R) u =
      (2 * n + 3) * (1 - 2 * u) * (shiftedLegendre (n + 1)).eval₂ (Int.castRingHom R) u -
        (n + 1) * (shiftedLegendre n).eval₂ (Int.castRingHom R) u := by
  have h := congrArg (eval₂RingHom' (Int.castRingHom R) u fun a => Int.cast_commute a u)
    (shiftedLegendre_succ_succ n)
  simp only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one] at h
  simpa only [eval₂RingHom'_apply, eval₂_X] using h

/-- **Bonnet's recurrence** for the Legendre polynomials `Pₙ(z) = P*ₙ((1 - z)/2)` at `z` in a
field in which `2 ≠ 0`: `(n + 2) Pₙ₊₂(z) = (2n + 3) z Pₙ₊₁(z) - (n + 1) Pₙ(z)`. -/
theorem legP_succ_succ {K : Type*} [Field K] [NeZero (2 : K)] (n : ℕ) (z : K) :
    ((n : K) + 2) * ((shiftedLegendre (n + 2)).map (Int.castRingHom K)).eval ((1 - z) / 2) =
      (2 * n + 3) * z * ((shiftedLegendre (n + 1)).map (Int.castRingHom K)).eval ((1 - z) / 2) -
        ((n : K) + 1) * ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  have h := shiftedLegendre_eval₂_succ_succ n ((1 - z) / 2)
  -- the variable of the shifted polynomials is `(1 - z)/2`, so `1 - 2 ((1 - z)/2) = z`
  rw [mul_div_cancel₀ (1 - z) (NeZero.ne (2 : K)), sub_sub_cancel] at h
  simpa only [eval₂_eq_eval_map] using h

/-- **Legendre polynomials as Gegenbauer polynomials** (DLMF 18.7.9): `Cₙ^{(1/2)}(z) = Pₙ(z)`, where
`Pₙ(z) = P*ₙ((1 - z)/2)`, at `z` in a field of characteristic zero. -/
theorem eval_gegenbauer_one_div_two {K : Type*} [Field K] [CharZero K] (n : ℕ) (z : K) :
    (gegenbauer (1 / 2 : K) n).eval z =
      ((shiftedLegendre n).map (Int.castRingHom K)).eval ((1 - z) / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [legP_one]; simp
  | more n ih₀ ih₁ =>
    have h := congrArg (eval z) (gegenbauer_add_two (1 / 2 : K) n)
    simp only [eval_mul, eval_sub, eval_C, eval_X, ih₀, ih₁] at h
    have hn : (n : K) + 2 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    refine mul_left_cancel₀ hn ?_
    linear_combination h - legP_succ_succ n z

/-- **The Christoffel–Darboux formula** for the shifted Legendre polynomials, evaluated in any
commutative ring: with `P*ₖ` Mathlib's `shiftedLegendre k`,
`2 (v − u) ∑_{k ≤ n} (2k + 1) P*ₖ(u) P*ₖ(v) = (n + 1)(P*ₙ₊₁(u) P*ₙ(v) − P*ₙ(u) P*ₙ₊₁(v))`. -/
theorem shiftedLegendre_christoffelDarboux {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    2 * (v - u) * ∑ k ∈ Finset.range (n + 1),
        (2 * k + 1 : R) * ((shiftedLegendre k).map (Int.castRingHom R)).eval u *
          ((shiftedLegendre k).map (Int.castRingHom R)).eval v =
      (n + 1 : R) * (((shiftedLegendre (n + 1)).map (Int.castRingHom R)).eval u *
          ((shiftedLegendre n).map (Int.castRingHom R)).eval v -
        ((shiftedLegendre n).map (Int.castRingHom R)).eval u *
          ((shiftedLegendre (n + 1)).map (Int.castRingHom R)).eval v) := by
  have bonnet (k : ℕ) (z : R) :
      ((k : R) + 1) * (shiftedLegendre (k + 1)).eval₂ (Int.castRingHom R) z =
        ((-2 * (2 * k + 1)) * z + (2 * k + 1)) *
          (shiftedLegendre k).eval₂ (Int.castRingHom R) z -
        k * (shiftedLegendre (k - 1)).eval₂ (Int.castRingHom R) z := by
    cases k with
    | zero => simp [shiftedLegendre_one]; ring
    | succ k =>
      have h := shiftedLegendre_eval₂_succ_succ k z
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.add_assoc]
      linear_combination h
  have h := christoffelDarboux_of_recurrence
    (fun k z => (shiftedLegendre k).eval₂ (Int.castRingHom R) z)
    (fun k => (k : R)) (fun k => 2 * k + 1) (fun k => -2 * (2 * k + 1))
    (by simp) (by simpa using bonnet) n u v
  simp only [Nat.cast_add, Nat.cast_one, eval₂_eq_eval_map] at h
  simp_rw [mul_assoc (-2 : R), ← Finset.mul_sum] at h
  linear_combination h

/-- **The confluent Christoffel–Darboux formula** for the shifted Legendre polynomials, as an
identity in `ℤ[X]`: `2 ∑_{k ≤ n} (2k + 1) P*ₖ² = (n + 1) W(P*ₙ₊₁, P*ₙ)`. -/
theorem shiftedLegendre_christoffelDarboux_confluent (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), (2 * k + 1 : ℤ[X]) * shiftedLegendre k ^ 2 =
      (n + 1 : ℤ[X]) * wronskian (shiftedLegendre (n + 1)) (shiftedLegendre n) := by
  have h := shiftedLegendre_christoffelDarboux n
    (TrivSqZeroExt.inl (X : ℤ[X]) : DualNumber ℤ[X])
    (TrivSqZeroExt.inl X + DualNumber.eps)
  have heval := DualNumber.aeval_inl_add_eps (R := ℤ) (A := ℤ[X]) X
  have hinl := aeval_algHom_apply (TrivSqZeroExt.inlAlgHom ℤ ℤ[X] ℤ[X]) X
  simp only [aeval_X_left, AlgHom.id_apply, aeval_def, RingHom.eq_intCast',
    TrivSqZeroExt.inlAlgHom_apply] at heval hinl
  -- Normalize the two ℤ-algebra structures through the unique ring homomorphism from ℤ.
  simp only [← eval₂_eq_eval_map, heval, hinl] at h
  have hs := congrArg TrivSqZeroExt.snd h
  have htwo : (2 : DualNumber ℤ[X]).fst = (2 : ℤ[X]) :=
    map_ofNat (TrivSqZeroExt.fstHom ℤ ℤ[X] ℤ[X]) 2
  simpa [DualNumber.snd_mul, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_sum, wronskian, pow_two,
    TrivSqZeroExt.fst_mul, htwo, mul_comm, mul_left_comm, mul_assoc] using hs

end TauCeti
