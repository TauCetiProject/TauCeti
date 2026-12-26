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
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.DualNumber.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Rodrigues
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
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

* `Polynomial.jacobi_zero_zero_eq_shiftedLegendre_comp`: `Pₙ^{(0,0)} = P*ₙ((1 - X)/2)`.
* `Polynomial.shiftedLegendre_map_eq_jacobi_comp`: `P*ₙ = Pₙ^{(0,0)}(1 - 2X)`.
* `Polynomial.aeval_shiftedLegendre`: `P*ₙ((1 - y)/2) = Pₙ^{(0,0)}(y)` at a real `y`.
* `Polynomial.coeff_jacobi_zero_zero_add_two`: the recurrence
  `(i + 2)(i + 1) p_{i+2} = (i(i + 1) − n(n + 1)) pᵢ` for the coefficients of `Pₙ^{(0,0)}`, from
  Legendre's equation.
* `Polynomial.jacobi_zero_zero_eq_gegenbauer`: `Pₙ^{(0,0)} = Cₙ^{(1/2)}`, and hence
  `Polynomial.coeff_jacobi_zero_zero_ne_zero`: the coefficient of `Xʲ`, `j ≤ n`, in `Pₙ^{(0,0)}`
  is nonzero when `n − j` is even (it vanishes when `n − j` is odd by
  `Polynomial.coeff_jacobi_eq_zero_of_odd`).
* `Polynomial.shiftedLegendre_succ_succ`: Bonnet's recurrence for the shifted Legendre
  polynomials, `(n + 2) P*ₙ₊₂ = (2n + 3) (1 - 2X) P*ₙ₊₁ - (n + 1) P*ₙ`, from the three-term
  recurrence of the Jacobi polynomials.
* `TauCeti.legP_succ_succ`: Bonnet's recurrence for the Legendre polynomials
  `Pₙ(z) = P*ₙ((1 - z)/2)` at `z` in a field in which `2 ≠ 0`.
* `TauCeti.shiftedLegendre_christoffelDarboux`: the weighted kernel identity for the shifted
  Legendre polynomials, evaluated in any commutative ring.
* `TauCeti.shiftedLegendre_christoffelDarboux_confluent`: the diagonal identity in Wronskian form.
* `Complex.ofReal_legP`: at a real argument the complex Legendre polynomial is the real
  polynomial evaluation coerced to `ℂ`.

## References

* NIST Digital Library of Mathematical Functions, Table 18.3.1 and equations 18.5.5, 18.9.1, 18.9.2.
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
evaluated at a real `y`. -/
theorem aeval_shiftedLegendre (n : ℕ) (y : ℝ) :
    aeval ((1 - y) / 2) (shiftedLegendre n) = (jacobi (0 : ℝ) 0 n).eval y := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp, aeval_def, eval₂_eq_eval_map]
  congr 1
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X]
  norm_num
  ring

/-- The recurrence `(i + 2)(i + 1) p_{i+2} = (i(i + 1) − n(n + 1)) pᵢ` for the coefficients of
the Legendre polynomial `Pₙ = Pₙ^{(0,0)}`, from Legendre's equation. -/
theorem coeff_jacobi_zero_zero_add_two {R : Type*} [CommRing R] [Algebra ℚ R] (n i : ℕ) :
    ((i : R) + 2) * (i + 1) * (jacobi (0 : R) 0 n).coeff (i + 2) =
      ((i : R) * (i + 1) - n * (n + 1)) * (jacobi (0 : R) 0 n).coeff i := by
  have h := congrArg (·.coeff i) (one_sub_X_sq_mul_derivative_derivative_jacobi (0 : R) 0 n)
  simp only [sub_self, map_zero, zero_add, add_zero, zero_sub, neg_mul, sub_mul, one_mul,
    coeff_add, coeff_sub, coeff_neg, coeff_zero, coeff_C_mul, mul_assoc,
    coeff_X_sq_mul_derivative_derivative, coeff_X_mul_derivative, coeff_derivative_derivative,
    Nat.cast_descFactorial_two] at h
  linear_combination h

/-- The Legendre polynomial `Pₙ = Pₙ^{(0,0)}` is the Gegenbauer polynomial `Cₙ^{(1/2)}`, over every
commutative `ℚ`-algebra. -/
theorem jacobi_zero_zero_eq_gegenbauer {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    jacobi (0 : R) 0 n = gegenbauer (algebraMap ℚ R (1 / 2)) n := by
  have h := ascPochhammer_smeval_smul_gegenbauer (algebraMap ℚ R (1 / 2)) n
  have h1 : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_add, add_halves, map_one]
  -- both normalizing factors are `(1)ₙ = n!`, which is invertible
  rw [h1, two_mul, h1, sub_self, ← eval_eq_smeval, ascPochhammer_eval_one] at h
  have hinv : algebraMap ℚ R (n ! : ℚ)⁻¹ * (n ! : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  rw [← one_smul R (jacobi _ _ _), ← hinv, mul_smul, ← h, ← mul_smul, hinv, one_smul]

/-- The coefficient of `Xʲ`, `j ≤ n`, in the Legendre polynomial `Pₙ = Pₙ^{(0,0)}` is nonzero when
`n − j` is even, over every nontrivial commutative `ℚ`-algebra. -/
theorem coeff_jacobi_zero_zero_ne_zero {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    {n j : ℕ} (hj : j ≤ n) (h : Even (n - j)) : (jacobi (0 : R) 0 n).coeff j ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  have hjk : j = n - 2 * k := by omega
  have hpos : 0 < (ascPochhammer ℚ (n - k)).eval (1 / 2 : ℚ) :=
    ascPochhammer_pos _ _ (by norm_num)
  -- the coefficient of `Cₙ^{(1/2)}` is `(-1)ᵏ 2ⁿ⁻²ᵏ (1/2)ₙ₋ₖ / (k! (n − 2k)!)`, the image of a
  -- positive rational number up to the unit `(-1)ᵏ`
  rw [jacobi_zero_zero_eq_gegenbauer, hjk, coeff_gegenbauer _ (by omega), ← eval_eq_smeval,
    ← ascPochhammer_map (algebraMap ℚ R), eval_map_algebraMap,
    aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.smul_def, ← map_mul,
    (isUnit_one.neg.pow k).mul_right_eq_zero.ne, _root_.map_ne_zero]
  positivity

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
