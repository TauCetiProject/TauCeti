/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Divisors
public import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Rational functions with infinitely many integer values

A rational function over `ℚ` taking integer values at infinitely many integers is a polynomial
(`TauCeti.exists_eq_algebraMap_of_infinite`). Its coefficients need not be integers: `X / 2`
takes integer values at all even integers.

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

/-- At all integers `n` where `φ` takes an integer value, its reduced denominator takes values
of the form `k / d` for a fixed nonzero integer `d` and a signed divisor `k` of `d²`, or zero
at a pole. -/
theorem RatFunc.exists_eval_denom_eq_div_of_eval_eq_intCast (φ : RatFunc ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ n m : ℤ, φ.eval (RingHom.id ℚ) n = m →
      ∃ k ∈ insert 0 (d ^ 2).divisors, φ.denom.eval (n : ℚ) = (k : ℚ) / d := by
  obtain ⟨A, B, hAB⟩ := φ.isCoprime_num_denom
  obtain ⟨⟨d, hd⟩, h⟩ := TauCeti.IsLocalization.exists_polynomial_map_eq_smul
    (nonZeroDivisors ℤ) ![A, B, φ.denom]
  have hd0 := nonZeroDivisors.ne_zero hd
  refine ⟨d, hd0, ?_⟩
  intro n m hm
  by_cases hQ : φ.denom.eval (n : ℚ) = 0
  · exact ⟨0, Finset.mem_insert_self .., by simp [hQ]⟩
  rw [RatFunc.eval_id_eq_div, div_eq_iff hQ] at hm
  have he (i : Fin 3) : ∃ z : ℤ, (z : ℚ) = d * (![A, B, φ.denom] i).eval (n : ℚ) := by
    obtain ⟨p, hp⟩ := h i
    refine ⟨p.eval n, ?_⟩
    simpa [eval_intCast_map, eval_smul, zsmul_eq_mul] using congrArg (Polynomial.eval (n : ℚ)) hp
  obtain ⟨a, ha⟩ := he 0
  obtain ⟨b, hb⟩ := he 1
  obtain ⟨k, hk⟩ := he 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at ha hb hk
  refine ⟨k, Finset.mem_insert_of_mem (Int.mem_divisors.mpr ⟨?_, pow_ne_zero _ hd0⟩),
    (eq_div_iff (Int.cast_ne_zero.mpr hd0)).mpr (by rw [hk, mul_comm])⟩
  refine ⟨a * m + b, Int.cast_injective (α := ℚ) ?_⟩
  have hbez := congrArg (Polynomial.eval (n : ℚ)) hAB
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hm] at hbez
  push_cast
  rw [ha, hb, hk]
  linear_combination -(d : ℚ) ^ 2 * hbez

/-- **Pólya–Szegő, Problem 93.** A rational function over `ℚ` taking integer values at
infinitely many integers is a polynomial. The hypothesis may count poles, where `RatFunc.eval`
returns zero. -/
theorem TauCeti.exists_eq_algebraMap_of_infinite {φ : RatFunc ℚ}
    (hφ : {n : ℤ | ∃ m : ℤ, φ.eval (RingHom.id ℚ) n = m}.Infinite) :
    ∃ f : ℚ[X], φ = algebraMap ℚ[X] (RatFunc ℚ) f := by
  suffices h : φ.denom = 1 by
    exact ⟨φ.num, by simpa [h] using φ.num_div_denom.symm⟩
  rw [← φ.monic_denom.natDegree_eq_zero]
  by_contra hdeg
  have := φ.denom.tendstoCofinite_of_natDegree_ne_zero hdeg
  obtain ⟨d, -, hd⟩ := φ.exists_eval_denom_eq_div_of_eval_eq_intCast
  have hfin := (insert 0 (d ^ 2).divisors).finite_toSet.image fun k : ℤ ↦ (k : ℚ) / d
  have hpre := Filter.TendstoCofinite.finite_preimage φ.denom.eval hfin
  apply hφ
  refine (hpre.preimage Int.cast_injective.injOn).subset ?_
  rintro n ⟨m, hm⟩
  obtain ⟨k, hk, he⟩ := hd n m hm
  exact ⟨k, hk, he.symm⟩
