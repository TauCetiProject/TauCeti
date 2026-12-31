/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.NumDenom
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Rational functions with infinitely many integer values

A rational function over `ℚ` taking integer values at infinitely many integers is a polynomial
(`TauCeti.exists_eq_algebraMap_of_infinite`). Its coefficients need not be integers: `X / 2`
takes integer values at all even integers. More generally, the criterion holds over the
fraction field of any unique factorization domain with finitely many units.

For `φ = P / Q` in lowest terms, write `A P + B Q = 1`. Clear the coefficients of `A`, `B`
and `Q` with one multiplier `d`. At an integer point `φ(n) = m` away from the poles,
`d Q(n)` divides `d²`, since its product with `d A(n) m + d B(n)` is `d²`. Thus `Q` takes
only finitely many values on these inputs, whereas a nonconstant polynomial has finite fibers.

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Part VIII, Problem 93,
  p. 130, Springer, 1976.
-/

public section

open Polynomial
open scoped nonZeroDivisors

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- At inputs in `R` where `φ` takes a value in `R`, its reduced denominator is `k / d`
for a fixed nonzero `d` in `R` and a divisor `k` of `d²`, or zero at a pole. -/
private theorem RatFunc.exists_eval_denom_eq_div_of_eval_eq_algebraMap (φ : RatFunc K) :
    ∃ d : R, d ≠ 0 ∧ ∀ n m : R, φ.eval (RingHom.id K) (algebraMap R K n) = algebraMap R K m →
      ∃ k : R, (k = 0 ∨ k ∣ d ^ 2) ∧
        φ.denom.eval (algebraMap R K n) = algebraMap R K k / algebraMap R K d := by
  obtain ⟨A, B, hAB⟩ := φ.isCoprime_num_denom
  obtain ⟨⟨d, hd⟩, h⟩ := TauCeti.IsLocalization.exists_polynomial_map_eq_smul
    (nonZeroDivisors R) ![A, B, φ.denom]
  have hdK : algebraMap R K d ≠ 0 := (IsLocalization.map_units K (⟨d, hd⟩ : R⁰)).ne_zero
  refine ⟨d, ne_zero_of_map hdK, ?_⟩
  intro n m hm
  by_cases hQ : φ.denom.eval (algebraMap R K n) = 0
  · exact ⟨0, Or.inl rfl, by simp [hQ]⟩
  rw [RatFunc.eval_id_eq_div, div_eq_iff hQ] at hm
  have he (i : Fin 3) : ∃ z : R, algebraMap R K z =
      algebraMap R K d * (![A, B, φ.denom] i).eval (algebraMap R K n) := by
    obtain ⟨p, hp⟩ := h i
    refine ⟨p.eval n, ?_⟩
    rw [← eval_map_apply, hp, eval_smul, Algebra.smul_def]
  obtain ⟨a, ha⟩ := he 0
  obtain ⟨b, hb⟩ := he 1
  obtain ⟨k, hk⟩ := he 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ha hb hk
  refine ⟨k, Or.inr ?_, (eq_div_iff hdK).mpr (by rw [hk, mul_comm])⟩
  refine ⟨a * m + b, IsFractionRing.injective R K ?_⟩
  have hbez := congrArg (Polynomial.eval (algebraMap R K n)) hAB
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hm] at hbez
  simp only [map_pow, map_mul, map_add, ha, hb, hk]
  linear_combination -(algebraMap R K d) ^ 2 * hbez

/-- Over the fraction field of a unique factorization domain `R` with finitely many units,
a rational function taking values in `R` at infinitely many inputs in `R` is a polynomial.
Poles count as inputs with value zero. -/
theorem TauCeti.exists_eq_algebraMap_of_infinite_eval_eq_algebraMap
    [UniqueFactorizationMonoid R] [Finite Rˣ] {φ : RatFunc K}
    (hφ : {n : R | ∃ m : R, φ.eval (RingHom.id K) (algebraMap R K n) = algebraMap R K m}.Infinite) :
    ∃ f : K[X], φ = algebraMap K[X] (RatFunc K) f := by
  suffices h : φ.denom = 1 by
    exact ⟨φ.num, by simpa [h] using φ.num_div_denom.symm⟩
  rw [← φ.monic_denom.natDegree_eq_zero]
  by_contra hdeg
  have := φ.denom.tendstoCofinite_of_natDegree_ne_zero hdeg
  obtain ⟨d, hd0, hd⟩ := φ.exists_eval_denom_eq_div_of_eval_eq_algebraMap (R := R)
  let := Fintype.ofFinite Rˣ
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd (d ^ 2) (pow_ne_zero _ hd0)
  have hfin := ((Set.toFinite {k : R | k ∣ d ^ 2}).insert 0).image fun k ↦
    algebraMap R K k / algebraMap R K d
  have hpre := Filter.TendstoCofinite.finite_preimage φ.denom.eval hfin
  apply hφ
  refine (hpre.preimage (IsFractionRing.injective R K).injOn).subset ?_
  rintro n ⟨m, hm⟩
  obtain ⟨k, hk, he⟩ := hd n m hm
  exact ⟨k, hk, he.symm⟩

/-- **Pólya–Szegő, Problem 93.** A rational function over `ℚ` taking integer values at
infinitely many integers is a polynomial. The hypothesis may count poles, where `RatFunc.eval`
returns zero. -/
theorem TauCeti.exists_eq_algebraMap_of_infinite {φ : RatFunc ℚ}
    (hφ : {n : ℤ | ∃ m : ℤ, φ.eval (RingHom.id ℚ) n = m}.Infinite) :
    ∃ f : ℚ[X], φ = algebraMap ℚ[X] (RatFunc ℚ) f :=
  TauCeti.exists_eq_algebraMap_of_infinite_eval_eq_algebraMap (R := ℤ) (φ := φ) hφ
