/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Group.Nat.Hom

/-!
# Bicharacters on the natural numbers

A value at the pair `(1, 1)` determines a multiplicative bicharacter on two copies of
the additive monoid of natural numbers.

On multidegrees `I →₀ ℕ`, two bicharacters whose values on simple degrees are mutually inverse
after transposition are mutually inverse after transposition on all multidegrees
(`AddChar.apply_swap_mul_apply_eq_one_of_single`).
-/

public section

namespace AddChar

variable {M : Type*} [CommMonoid M]

/-- The bicharacter on the natural numbers obtained by specifying its value at `(1, 1)`. -/
def natBichar (q : M) : AddChar ℕ (AddChar ℕ M) :=
  toMonoidHomEquiv.symm (powersHom _ (toMonoidHomEquiv.symm (powersHom _ q)))

/-- Evaluation of the natural-number bicharacter raises its parameter to the product of degrees. -/
@[simp]
theorem natBichar_apply (q : M) (j i : ℕ) : natBichar q j i = q ^ (j * i) := by
  simp only [natBichar, toMonoidHomEquiv_symm_apply, powersHom_apply,
    toAdd_ofAdd, pow_eq_nsmul, AddChar.nsmul_apply]
  rw [← pow_mul, Nat.mul_comm]

/-- The parameter one gives the trivial bicharacter. -/
@[simp]
theorem natBichar_one : natBichar (1 : M) = 1 := by
  ext j i
  simp

/-- Two bicharacters on multidegrees whose values on simple degrees are mutually inverse, after
transposition, are mutually inverse on all multidegrees: `ψ' n m * ψ m n = 1`. -/
theorem apply_swap_mul_apply_eq_one_of_single {I R : Type*} [CommMonoid R]
    {ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}
    (h : ∀ i j, ψ' (Finsupp.single j 1) (Finsupp.single i 1) *
      ψ (Finsupp.single i 1) (Finsupp.single j 1) = 1) (m n : I →₀ ℕ) :
    ψ' n m * ψ m n = 1 := by
  have hs (i : I) (k : ℕ) : Finsupp.single i k = k • Finsupp.single i 1 := by simp
  induction m using Finsupp.induction_linear with
  | zero => simp [map_zero_eq_one]
  | add m m' hm hm' =>
    rw [map_add_eq_mul, map_add_eq_mul, _root_.mul_apply, mul_mul_mul_comm, hm, hm', one_mul]
  | single i k =>
    induction n using Finsupp.induction_linear with
    | zero => simp [map_zero_eq_one]
    | add n n' hn hn' =>
      rw [map_add_eq_mul, _root_.mul_apply, map_add_eq_mul, mul_mul_mul_comm, hn, hn', one_mul]
    | single j l =>
      rw [hs i k, hs j l]
      simp only [map_nsmul_eq_pow, _root_.pow_apply, ← pow_mul, mul_comm l k, ← mul_pow, h i j,
        one_pow]

end AddChar
