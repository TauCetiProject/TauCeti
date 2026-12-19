/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Nat.Hom
import TauCeti.Data.Finsupp.Multiset

/-!
# Bicharacters on the natural numbers

A value at the pair `(1, 1)` determines a multiplicative bicharacter on two copies of
the additive monoid of natural numbers.

On multidegrees `I →₀ ℕ`, any matrix `χ` is the matrix of values on simple degrees of the
bicharacter `AddChar.finsuppBichar χ`. Two bicharacters whose values on simple degrees are
mutually inverse after transposition are mutually inverse after transposition on all
multidegrees (`AddChar.apply_swap_mul_apply_eq_one_of_single`); in particular this holds for
bicharacters with values a symmetric matrix and its pointwise inverse
(`AddChar.apply_swap_mul_apply_eq_one_of_mul_eq_one`).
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

/-- The bicharacter on multidegrees with values `χ i j` on simple degrees,
`finsuppBichar χ m n = ∏ i j, χ i j ^ (m i * n j)`. -/
noncomputable def finsuppBichar {I : Type*} (χ : I → I → M) :
    AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) M) where
  toFun m :=
    { toFun := fun n => m.prod fun i a => n.prod fun j b => χ i j ^ (a * b)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun n n' => by
        rw [← Finsupp.prod_mul]
        exact Finsupp.prod_congr fun i _ =>
          Finsupp.prod_add_index' (fun j => by simp) fun j b b' => by rw [mul_add, pow_add] }
  map_zero_eq_one' := by ext n; simp
  map_add_eq_mul' m m' := by
    ext n
    rw [_root_.mul_apply]
    exact Finsupp.prod_add_index' (h := fun i a => n.prod fun j b => χ i j ^ (a * b))
      (fun i => by simp) fun i a a' => by
        rw [← Finsupp.prod_mul]
        exact Finsupp.prod_congr fun j _ => by rw [add_mul, pow_add]

/-- The bicharacter of a matrix as a product over the supports of the two multidegrees. -/
theorem finsuppBichar_apply {I : Type*} (χ : I → I → M) (m n : I →₀ ℕ) :
    finsuppBichar χ m n = m.prod fun i a => n.prod fun j b => χ i j ^ (a * b) := (rfl)

/-- The bicharacter of a matrix takes the value `χ i j` on the simple degrees `i` and `j`. -/
@[simp]
theorem finsuppBichar_single_single {I : Type*} (χ : I → I → M) (i j : I) :
    finsuppBichar χ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j := by
  simp [finsuppBichar_apply]

/-- Two bicharacters on multidegrees whose values on simple degrees are mutually inverse, after
transposition, are mutually inverse on all multidegrees: `ψ' n m * ψ m n = 1`. -/
theorem apply_swap_mul_apply_eq_one_of_single {I R : Type*} [CommMonoid R]
    {ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}
    (h : ∀ i j, ψ' (Finsupp.single j 1) (Finsupp.single i 1) *
      ψ (Finsupp.single i 1) (Finsupp.single j 1) = 1) (m n : I →₀ ℕ) :
    ψ' n m * ψ m n = 1 := by
  have hs (i : I) (n : I →₀ ℕ) : ψ' n (Finsupp.single i 1) * ψ (Finsupp.single i 1) n = 1 := by
    induction n using Finsupp.induction_add_single_one with
    | zero => simp [map_zero_eq_one]
    | add_single_one j n hn =>
      simp only [map_add_eq_mul, _root_.mul_apply]
      rw [mul_mul_mul_comm, hn, h i j, one_mul]
  induction m using Finsupp.induction_add_single_one with
  | zero => simp [map_zero_eq_one]
  | add_single_one i m hm =>
    simp only [map_add_eq_mul, _root_.mul_apply]
    rw [mul_mul_mul_comm, hm, hs, one_mul]

/-- Bicharacters on multidegrees with values a symmetric matrix `χ` and its pointwise inverse `χ'`
on simple degrees are mutually inverse after transposition. -/
theorem apply_swap_mul_apply_eq_one_of_mul_eq_one {I R : Type*} [CommMonoid R]
    {χ χ' : I → I → R} (hχ : ∀ i j, χ i j = χ j i) (hinv : ∀ i j, χ' i j * χ i j = 1)
    {ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
    (hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = χ' i j) (m n : I →₀ ℕ) :
    ψ n m * ψ' m n = 1 :=
  apply_swap_mul_apply_eq_one_of_single (fun i j => by rw [hψ, hψ', hχ j i, mul_comm, hinv]) m n

end AddChar
