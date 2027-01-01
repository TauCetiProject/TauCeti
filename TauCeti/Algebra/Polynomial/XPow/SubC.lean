/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Roots, splitting, coprimality and divisibility of `X ^ n - C a`

For `n ≠ 0`, membership in the root set of `X ^ n - C a` is the equation `x ^ n = a` in any
domain algebra; for `n = 0` the root set is empty. For `n = 2`, a single square root `δ` of `a`
splits the binomial over any commutative ring: its linear factors have roots `δ` and `-δ`. No
primitive root of unity is needed, so the splitting statement also applies in characteristic `2`.
Over any commutative ring, `X ^ m - C a` and `X ^ n - C b` are coprime when `a ^ n - b ^ m` is a
unit, since modulo both of them `X ^ (m * n)` is equal to `a ^ n` and to `b ^ m`.
Over an ordered field, `X ^ 2 + 1 = X ^ 2 - C (-1)` is irreducible since `-1` is not a square.
Over any nontrivial ring, the monic `X ^ n - C a` of degree `n` does not divide the geometric sum
`1 + X + ⋯ + X ^ (n - 1)`, which is monic of degree `n - 1`.

## Main results

* `Polynomial.mem_rootSet_X_pow_sub_C`: root-set membership is an `n`-th power equation.
* `Polynomial.ne_zero_of_mem_rootSet_X_pow_sub_C`: a root of `X ^ n - C a` forces `n ≠ 0`.
* `Polynomial.X_pow_two_sub_C_eq_mul`: a square root `δ` of `a` factors `X ^ 2 - C a` as
  `(X - C δ) * (X - C (-δ))`.
* `Polynomial.splits_map_X_pow_two_sub_C`: a square root splits the quadratic binomial.
* `Polynomial.map_X_pow_sub_C_eq_X_sub_C_pow`: in exponential characteristic `p`, a `p`-th root
  `δ` of `a` makes `X ^ p - C a` the `p`-th power `(X - C δ) ^ p`.
* `Polynomial.isCoprime_X_pow_sub_C_X_pow_sub_C`: `X ^ m - C a` and `X ^ n - C b` are coprime when
  `a ^ n - b ^ m` is a unit.
* `Polynomial.irreducible_X_sq_add_one`: `X ^ 2 + 1` is irreducible over an ordered field.
* `Polynomial.not_X_pow_sub_C_dvd_geom_sum`: `X ^ n - C a` does not divide
  `1 + X + ⋯ + X ^ (n - 1)`.
-/

public section

namespace Polynomial

universe u v

section RootSet

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [IsDomain E]
  [Algebra F E] {a : F}

/-- An element of a domain algebra is a root of `X ^ n - C a` exactly when its `n`-th power
is `a`. -/
@[simp]
theorem mem_rootSet_X_pow_sub_C {n : ℕ} (hn : n ≠ 0) {x : E} :
    x ∈ ((X : F[X]) ^ n - C a).rootSet E ↔ x ^ n = algebraMap F E a := by
  rw [(monic_X_pow_sub_C a hn).mem_rootSet, map_sub, aeval_X_pow, aeval_C,
    sub_eq_zero]

/-- A root of `X ^ n - C a` in a domain algebra forces `n ≠ 0`: for `n = 0` the binomial is the
constant `C (1 - a)`, whose root set is empty (`Polynomial.rootSet_C`, which covers the zero
polynomial by the convention `rootSet 0 = ∅`). -/
theorem ne_zero_of_mem_rootSet_X_pow_sub_C {n : ℕ} {x : E}
    (hx : x ∈ ((X : F[X]) ^ n - C a).rootSet E) : n ≠ 0 := by
  rintro rfl
  rw [pow_zero, ← C_1, ← C_sub, rootSet_C] at hx
  exact Set.notMem_empty x hx

end RootSet

section Splits

/-- A square root `δ` of `a` factors `X ^ 2 - C a` as `(X - C δ) * (X - C (-δ))`. The ring need
not be commutative, since `X` commutes with every constant. -/
theorem X_pow_two_sub_C_eq_mul {R : Type*} [Ring R] {a δ : R} (hδ : δ ^ 2 = a) :
    X ^ 2 - C a = (X - C δ) * (X - C (-δ)) := by
  rw [← hδ, C_pow, C_neg, sub_neg_eq_add, sq, sq, (commute_X (C δ)).mul_self_sub_mul_self_eq']

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [Algebra F E] {a : F} {δ : E}

/-- A square root of `a` in `E` splits `X ^ 2 - C a` there: the two linear factors are `X - C δ`
and `X + C δ`. Unlike `Polynomial.X_pow_sub_C_splits_of_isPrimitiveRoot` this needs no primitive
root of unity, so it also covers characteristic `2`, where the two factors coincide. -/
theorem splits_map_X_pow_two_sub_C (hδ : δ ^ 2 = algebraMap F E a) :
    (((X : F[X]) ^ 2 - C a).map (algebraMap F E)).Splits := by
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, X_pow_two_sub_C_eq_mul hδ]
  exact (Splits.X_sub_C δ).mul (Splits.X_sub_C (-δ))

/-- In exponential characteristic `p`, a `p`-th root `δ` of `a` in `E` makes `X ^ p - C a` a
`p`-th power there: its image in `E[X]` is `(X - C δ) ^ p`. -/
theorem map_X_pow_sub_C_eq_X_sub_C_pow (p : ℕ) [ExpChar E p] (hδ : δ ^ p = algebraMap F E a) :
    ((X : F[X]) ^ p - C a).map (algebraMap F E) = (X - C δ) ^ p := by
  rw [sub_pow_expChar, ← C_pow, hδ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]

end Splits

/-- If `a ^ n - b ^ m` is a unit, then `X ^ m - C a` and `X ^ n - C b` are coprime: modulo both of
them, `X ^ (m * n)` is equal to `a ^ n` and to `b ^ m`. -/
theorem isCoprime_X_pow_sub_C_X_pow_sub_C {R : Type*} [CommRing R] {a b : R} {m n : ℕ}
    (h : IsUnit (a ^ n - b ^ m)) : IsCoprime (X ^ m - C a) (X ^ n - C b) := by
  obtain ⟨p, hp⟩ := sub_dvd_pow_sub_pow (X ^ m : R[X]) (C a) n
  obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (X ^ n : R[X]) (C b) m
  obtain ⟨u, hu⟩ := h.exists_left_inv
  have hone : (C u * (C a ^ n - C b ^ m) : R[X]) = 1 := by
    rw [← C_pow, ← C_pow, ← C_sub, ← C_mul, hu, C_1]
  have hpow : (X ^ m : R[X]) ^ n = (X ^ n) ^ m := pow_right_comm X m n
  refine ⟨-C u * p, C u * q, ?_⟩
  rw [← hone]
  linear_combination C u * hp - C u * hq - C u * hpow

/-- **`X ^ 2 + 1` is irreducible over an ordered field**: a square is never `-1`. -/
theorem irreducible_X_sq_add_one (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : Irreducible (X ^ 2 + 1 : K[X]) := by
  have h := _root_.irreducible_X_pow_sub_C_of_prime Nat.prime_two (a := (-1 : K))
    fun b hb ↦ by nlinarith [sq_nonneg b]
  simpa [sub_eq_add_neg] using h

section GeomSum

variable {R : Type u} [Ring R] [Nontrivial R]

/-- For `n ≠ 0`, `X ^ n - C a` does not divide `1 + X + ⋯ + X ^ (n - 1)`, which is nonzero of
degree less than `n`. -/
theorem not_X_pow_sub_C_dvd_geom_sum (a : R) {n : ℕ} (hn : n ≠ 0) :
    ¬ (X ^ n - C a : R[X]) ∣ ∑ k ∈ Finset.range n, X ^ k := fun hdvd ↦ by
  have hdeg := (monic_X_pow_sub_C a hn).natDegree_le_of_dvd (monic_geom_sum_X hn).ne_zero hdvd
  have hle : (∑ k ∈ Finset.range n, X ^ k : R[X]).natDegree ≤ n - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ by
      rw [natDegree_X_pow]
      have := Finset.mem_range.mp hk
      lia
  rw [natDegree_X_pow_sub_C] at hdeg
  lia

end GeomSum

end Polynomial
