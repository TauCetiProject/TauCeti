/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.LinearAlgebra.Matrix.Hankel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Catalan.Determinant
import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic

/-!
# Hankel determinants of the Catalan numbers

The Hankel determinant of the shifted Catalan numbers `C_(k + β)` of size `n` is the case
`α i = i + β` of the Gessel–Viennot determinant `TauCeti.det_catalan_add`. Over a field of
characteristic zero it is

  `det (C_(i + j + β))_{i, j < n} = ∏_{k < β} (2n + 2k)! k! / ((2k)! (2n + k)!)`.

For the shifts `β = 0, 1, 2` this gives the classical values `1`, `1` and `n + 1`, which hold
over every commutative ring because the determinants are integers.

## Main statements

* `TauCeti.hankelDet_catalan_add`: the Hankel determinant of `C_(k + β)` over a field of
  characteristic zero, as a product of `β` factors.
* `TauCeti.hankelDet_catalan`: `det (C_(i + j))_{i, j < n} = 1`.
* `TauCeti.hankelDet_catalan_add_one`: `det (C_(i + j + 1))_{i, j < n} = 1`.
* `TauCeti.hankelDet_catalan_add_two`: `det (C_(i + j + 2))_{i, j < n} = n + 1`.

## Implementation notes

With `α i = i + β`, the factor `∏_{i < j} (α j - α i)` of `TauCeti.det_catalan_add` is the
superfactorial `0! 1! ⋯ (n - 1)!`. With `Φ i = (2i)! / (i! (i + n)!)`, the factor of row `i` is
then `Φ (β + i) / Φ i`, so the product over `i < n` telescopes to `∏_{k < β} Φ (n + k) / Φ k`.

## References

* C. Krattenthaler, *Determinants of (generalised) Catalan numbers*, arXiv:0709.3044v1 (2007);
  J. Statist. Plann. Inference 140 (2010), 2260–2270: (1.1)–(1.3) (p. 2) and Remark (a) after
  Theorem 3 (p. 4).
-/

public section

open Finset Nat

namespace TauCeti

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- The Hankel determinant of `C_(k + β)` is the product of `TauCeti.det_catalan_add` for
`α i = i + β`, with the factor `∏_{i < j} (α j - α i)` written as `∏_{i < n} i!`. -/
private theorem hankelDet_catalan_add_eq_prod_range (β n : ℕ) :
    hankelDet (fun k => (catalan (k + β) : K)) n =
      ∏ i ∈ range n, ((i ! * (i + n)! * (2 * (i + β))! : ℕ) : K) /
        (((2 * i)! * (i + β)! * (i + β + n)! : ℕ) : K) := by
  have hM : hankelMatrix (fun k => (catalan (k + β) : K)) n =
      Matrix.of fun i j : Fin n => (catalan ((i : ℕ) + β + j) : K) := by
    ext i j
    rw [hankelMatrix_apply, Matrix.of_apply, Nat.add_right_comm]
  have hV : ∏ i : Fin n, ∏ j ∈ Ioi i, ((((j : ℕ) + β : ℕ) : K) - (((i : ℕ) + β : ℕ) : K)) =
      ∏ i ∈ range n, (i ! : K) := by
    calc _ = ∏ i : Fin n, ∏ j ∈ Ioi i, ((j : K) - i) :=
          prod_congr rfl fun i _ => prod_congr rfl fun j _ => by push_cast; ring
      _ = ((n - 1).superFactorial : K) := prod_Ioi_sub_eq_superFactorial K n
      _ = ∏ i ∈ range n, (i ! : K) := by
          cases n with
          | zero => simp
          | succ m => rw [Nat.add_sub_cancel, ← Nat.prod_range_succ_factorial, Nat.cast_prod]
  rw [← det_hankelMatrix, hM, det_catalan_add (fun i : Fin n => (i : ℕ) + β), hV,
    Fin.prod_univ_eq_prod_range (fun i => ((((i + n)! * (2 * (i + β))! : ℕ) : K) /
      (((2 * i)! * (i + β)! * (i + β + n)! : ℕ) : K))), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  push_cast
  ring

/-- **Hankel determinants of the shifted Catalan numbers.** Over a field of characteristic zero,
`det (C_(i + j + β))_{i, j < n} = ∏_{k < β} (2n + 2k)! k! / ((2k)! (2n + k)!)`. -/
theorem hankelDet_catalan_add (β n : ℕ) :
    hankelDet (fun k => (catalan (k + β) : K)) n =
      ∏ k ∈ range β, (((2 * n + 2 * k)! * k ! : ℕ) : K) / (((2 * k)! * (2 * n + k)! : ℕ) : K) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → K, Φ = fun i => ((2 * i)! : K) / ((i ! : K) * ((i + n)! : K)) :=
    ⟨_, rfl⟩
  have hΦ0 (i : ℕ) : Φ i ≠ 0 := by simp [hΦ, factorial_ne_zero]
  have hrow (i : ℕ) : ((i ! * (i + n)! * (2 * (i + β))! : ℕ) : K) /
      (((2 * i)! * (i + β)! * (i + β + n)! : ℕ) : K) = Φ (β + i) / Φ i := by
    simp only [hΦ, Nat.add_comm β i]
    push_cast
    field_simp
  have hcol (k : ℕ) : (((2 * n + 2 * k)! * k ! : ℕ) : K) / (((2 * k)! * (2 * n + k)! : ℕ) : K) =
      Φ (n + k) / Φ k := by
    simp only [hΦ]
    rw [show 2 * (n + k) = 2 * n + 2 * k by ring, show n + k + n = 2 * n + k by ring,
      Nat.add_comm k n]
    push_cast
    field_simp
    -- Cancel the common factor `(n + k)!` of the numerator and the denominator.
    rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (factorial_ne_zero (n + k)))]
  rw [hankelDet_catalan_add_eq_prod_range, prod_congr rfl fun i _ => hrow i,
    prod_congr rfl fun k _ => hcol k, prod_div_distrib, prod_div_distrib,
    div_eq_div_iff (prod_ne_zero_iff.mpr fun i _ => hΦ0 i)
      (prod_ne_zero_iff.mpr fun k _ => hΦ0 k)]
  -- Both products are `∏_{i < n + β} Φ i`, split at `β` and at `n`.
  have h := prod_range_add Φ β n
  rw [Nat.add_comm, prod_range_add] at h
  linear_combination h.symm

end Field

section CommRing

variable {R : Type*} [CommRing R]

/-- The Hankel determinants of `C_(k + β)` are integers: their value over `ℚ` is their value over
every commutative ring. -/
private theorem hankelDet_catalan_add_eq_intCast {β n : ℕ} {c : ℤ}
    (h : hankelDet (fun k => (catalan (k + β) : ℚ)) n = c) :
    hankelDet (fun k => (catalan (k + β) : R)) n = c := by
  have hZ : hankelDet (fun k => (catalan (k + β) : ℤ)) n = c :=
    Int.cast_injective (α := ℚ) (by simpa using h)
  simpa using congrArg (Int.cast : ℤ → R) hZ

/-- **The Hankel determinants of the Catalan numbers are `1`:** `det (C_(i + j))_{i, j < n} = 1`
over every commutative ring. -/
theorem hankelDet_catalan (n : ℕ) : hankelDet (fun k => (catalan k : R)) n = 1 := by
  simpa using hankelDet_catalan_add_eq_intCast (R := R) (β := 0) (c := 1)
    (by simpa using hankelDet_catalan_add (K := ℚ) 0 n)

/-- **The Hankel determinants of the shifted Catalan numbers `C_(k + 1)` are `1`:**
`det (C_(i + j + 1))_{i, j < n} = 1` over every commutative ring. -/
theorem hankelDet_catalan_add_one (n : ℕ) :
    hankelDet (fun k => (catalan (k + 1) : R)) n = 1 := by
  simpa using hankelDet_catalan_add_eq_intCast (R := R) (β := 1) (c := 1)
    (by simpa [div_self, Nat.factorial_ne_zero] using hankelDet_catalan_add (K := ℚ) 1 n)

/-- **The Hankel determinants of the shifted Catalan numbers `C_(k + 2)`:**
`det (C_(i + j + 2))_{i, j < n} = n + 1` over every commutative ring. -/
theorem hankelDet_catalan_add_two (n : ℕ) :
    hankelDet (fun k => (catalan (k + 2) : R)) n = n + 1 := by
  have hf : ((2 * n + 2)! : ℚ) = (2 * n + 2) * (2 * n + 1)! := by
    rw [Nat.factorial_succ (2 * n + 1)]
    push_cast
    ring
  have h : hankelDet (fun k => (catalan (k + 2) : ℚ)) n = ((n + 1 : ℤ) : ℚ) := by
    rw [hankelDet_catalan_add, prod_range_succ, prod_range_one]
    simp only [mul_zero, add_zero, mul_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_mul, one_mul]
    rw [hf]
    field_simp
    push_cast
    ring
  simpa using hankelDet_catalan_add_eq_intCast (R := R) h

end CommRing

end TauCeti
