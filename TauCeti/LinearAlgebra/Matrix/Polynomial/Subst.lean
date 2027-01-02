/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic

/-!
# Substituting a multiple of the variable by a matrix into a polynomial

Let `A` be an algebra, possibly noncommutative, over a commutative semiring `R`, and `f` a square
matrix over `R`, of size `κ`. The entries of `f` are central in `A`, so there is a homomorphism of
`R`-algebras from `A[X]` to the `κ × κ` matrices over `A[X]` which sends `a ∈ A` to the scalar
matrix `a` and `X` to `f X`. We call it `Matrix.polynomialSubst`. The image of `a X ^ n` is the
matrix `f ^ n` with its entries multiplied by `a X ^ n`.

## Main definitions

* `Matrix.polynomialSubst`: the homomorphism `A[X] →ₐ[R] Matrix κ κ A[X]` with `X ↦ f X`.

## Main results

* `Matrix.polynomialSubst_C`, `Matrix.polynomialSubst_X`, `Matrix.polynomialSubst_monomial`: its
  values on constants, on the variable and on monomials.
* `Matrix.coeff_polynomialSubst_apply`: the coefficients of the entries of its values.
* `Matrix.map_constantCoeff_polynomialSubst`: substituting `f X` for `X` does not change the value
  at `X = 0`.
-/

public section

noncomputable section

open Polynomial

namespace Matrix

variable {R : Type*} (A : Type*) {κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Fintype κ] [DecidableEq κ]

/-- The substitution `X ↦ f X` of a multiple of the variable by a square matrix `f` over `R` into
the polynomials over an `R`-algebra `A`, as a homomorphism of `R`-algebras from `A[X]` to the
matrices over `A[X]`. Constants go to scalar matrices. -/
def polynomialSubst (f : Matrix κ κ R) : A[X] →ₐ[R] Matrix κ κ A[X] :=
  eval₂AlgHom ((scalarAlgHom κ R).comp CAlgHom) (f.map fun r ↦ monomial 1 (algebraMap R A r))
    fun a ↦ by
      rw [commute_iff_eq]
      ext i j : 1
      simp [C_mul_monomial, monomial_mul_C, Algebra.commutes]

variable {A}

/-- The substitution `X ↦ f X` sends a constant to a scalar matrix. -/
@[simp]
theorem polynomialSubst_C (f : Matrix κ κ R) (a : A) :
    polynomialSubst A f (C a) = diagonal fun _ ↦ C a := by
  simp [polynomialSubst]

/-- The substitution `X ↦ f X` sends `X` to `f X`. -/
@[simp]
theorem polynomialSubst_X (f : Matrix κ κ R) :
    polynomialSubst A f X = f.map fun r ↦ monomial 1 (algebraMap R A r) := by
  simp [polynomialSubst]

/-- The substitution `X ↦ f X` sends `a X ^ n` to the matrix `f ^ n` with its entries multiplied
by `a X ^ n`. -/
@[simp]
theorem polynomialSubst_monomial (f : Matrix κ κ R) (n : ℕ) (a : A) :
    polynomialSubst A f (monomial n a) = (f ^ n).map fun r ↦ monomial n (r • a) := by
  induction n with
  | zero =>
    ext i j : 1
    obtain rfl | hij := eq_or_ne i j <;> simp [*]
  | succ n ih =>
    rw [← monomial_mul_X, map_mul, ih, polynomialSubst_X, pow_succ]
    ext i j : 1
    simp [Matrix.mul_apply, monomial_mul_monomial, Finset.sum_smul, ← Algebra.commutes,
      ← Algebra.smul_def, smul_smul, mul_comm]

/-- The coefficients of the entries of the image of `p` under the substitution `X ↦ f X`. -/
@[simp]
theorem coeff_polynomialSubst_apply (f : Matrix κ κ R) (p : A[X]) (i j : κ) (n : ℕ) :
    (polynomialSubst A f p i j).coeff n = (f ^ n) i j • p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a => by_cases h : m = n <;> simp [coeff_monomial, h]

/-- The substitution `X ↦ f X` does not change the value at `X = 0`. -/
@[simp]
theorem map_constantCoeff_polynomialSubst (f : Matrix κ κ R) (p : A[X]) :
    (polynomialSubst A f p).map constantCoeff = diagonal fun _ ↦ p.coeff 0 := by
  ext i j
  obtain rfl | hij := eq_or_ne i j <;> simp [*]

end Matrix
