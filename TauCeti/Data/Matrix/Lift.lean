/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Basis

/-!
# Algebra maps out of matrix algebras

An algebra map out of the matrix algebra `Mₙ(A)` is determined by two pieces of data: the images
`E a b` of the matrix units, which form a complete system of matrix units
(`TauCeti.IsMatrixUnits`: `E a b * E c d = δ_bc E a d` and `∑ₐ E a a = 1`), and an algebra map
`φ` out of `A`, the image of the scalar matrices, whose values commute with every `E a b`.
Conversely, every such pair defines the algebra map `M ↦ ∑_{a, b} φ (M a b) * E a b`. This is the
universal property of `Mₙ(A) ≅ A ⊗ Mₙ(R)`, stated without tensor products. It provides algebra
maps out of a matrix algebra, for instance inverses of maps onto one, from matrix units found in
the target.

When the entries are the scalars themselves, an algebra map `Mₙ(A) →ₐ[A] R` is the same thing as
a complete system of matrix units in `R`: the system `E` corresponds to `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`.

## Main definitions

* `TauCeti.IsMatrixUnits E`: the family `E` is a complete system of matrix units.
* `Matrix.liftOfMatrixUnits`: the algebra map `Mₙ(A) →ₐ[R] B`, `M ↦ ∑_{a, b} φ (M a b) * E a b`.
* `TauCeti.IsMatrixUnits.liftAlgHom`: the `A`-algebra map `Mₙ(A) →ₐ[A] R`,
  `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`.
* `TauCeti.matrixUnitsEquivAlgHom`: complete systems of matrix units in an `A`-algebra `R`
  correspond to `A`-algebra maps `Mₙ(A) →ₐ[A] R`.

## Main results

* `Matrix.isMatrixUnits_single_one`: the matrix units of `Mₙ(α)` are a complete system.
* `Matrix.liftOfMatrixUnits_single`, `Matrix.liftOfMatrixUnits_diagonal` and
  `Matrix.liftOfMatrixUnits_scalar`: the lift sends a matrix unit to `E a b`, a diagonal matrix
  to `∑ₐ φ (x a) * E a a` and a scalar matrix to its value under `φ`.
* `Matrix.algHom_ext`: algebra maps out of `Mₙ(A)` agreeing on the scalar matrices and on the
  matrix units are equal.
-/

public section

namespace TauCeti

/-- A **complete system of matrix units** in a semiring `R`, indexed by a finite type `n`: a
family `Eᵢⱼ` with `Eᵢⱼ Eₖₗ = δⱼₖ Eᵢₗ` and `∑ᵢ Eᵢᵢ = 1`. The matrix units of `Mₙ(α)` are the
standard example (`Matrix.isMatrixUnits_single_one`).

No star is involved. In a star algebra, `TauCeti.IsStarMatrixUnits` is the notion with
`star Eᵢⱼ = Eⱼᵢ`, for any index type and without the condition `∑ᵢ Eᵢᵢ = 1`. -/
structure IsMatrixUnits {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] (E : n → n → R) :
    Prop where
  /-- The multiplication rule `Eᵢⱼ Eₖₗ = δⱼₖ Eᵢₗ`. -/
  mul_eq (i j k l : n) : E i j * E k l = if j = k then E i l else 0
  /-- The diagonal matrix units sum to `1`. -/
  sum_eq_one : ∑ i, E i i = 1

namespace IsMatrixUnits

variable {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] {E : n → n → R}
  (hE : IsMatrixUnits E)
include hE

/-- `Eᵢⱼ Eⱼₗ = Eᵢₗ`. -/
theorem mul_same (i j l : n) : E i j * E j l = E i l := by
  simp [hE.mul_eq]

/-- `Eᵢⱼ Eₖₗ = 0` for `j ≠ k`. -/
theorem mul_of_ne {j k : n} (h : j ≠ k) (i l : n) : E i j * E k l = 0 := by
  simp [hE.mul_eq, h]

/-- The diagonal matrix units are idempotent. -/
theorem isIdempotentElem (i : n) : IsIdempotentElem (E i i) :=
  hE.mul_same i i i

/-- `E_{bk} Eᵢⱼ E_{lb}` is `E_{bb}` if `(i, j) = (k, l)`, and `0` otherwise. -/
theorem mul_mul_eq (b i j k l : n) :
    E b k * E i j * E l b = if i = k ∧ j = l then E b b else 0 := by
  rw [hE.mul_eq, ite_mul, zero_mul, hE.mul_eq]
  by_cases hki : i = k <;> by_cases hjl : j = l <;> simp [hki, hjl, eq_comm]

/-- The image of a complete system of matrix units under a ring homomorphism is a complete
system of matrix units. -/
theorem map {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (f : F) :
    IsMatrixUnits fun i j ↦ f (E i j) where
  mul_eq i j k l := by rw [← map_mul, hE.mul_eq, apply_ite f, map_zero]
  sum_eq_one := by rw [← map_sum, hE.sum_eq_one, map_one]

end IsMatrixUnits

end TauCeti

namespace Matrix

/-- The matrix units `Matrix.single i j 1` of `Mₙ(R)` are a complete system of matrix units. -/
theorem isMatrixUnits_single_one {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] :
    TauCeti.IsMatrixUnits fun i j : n ↦ single i j (1 : R) where
  mul_eq i j k l := by
    by_cases h : j = k
    · simp [h]
    · simp [h, single_mul_single_of_ne]
  sum_eq_one := sum_single_one

variable {n R A B : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Algebra maps out of a matrix algebra are determined by the scalar matrices and the matrix
units. -/
theorem algHom_ext {f g : Matrix n n A →ₐ[R] B} (hs : ∀ x, f (scalar n x) = g (scalar n x))
    (hE : ∀ a b, f (single a b 1) = g (single a b 1)) : f = g := by
  ext M
  rw [eq_sum_sum_scalar_mul_single M]
  simp only [map_sum, map_mul, hs, hE]

/-- The algebra map out of the matrix algebra `Mₙ(A)` determined by an algebra map `φ` on the
scalar matrices and a complete system of matrix units `E` commuting with the image of `φ`:
`M ↦ ∑_{a, b} φ (M a b) * E a b`. -/
def liftOfMatrixUnits (φ : A →ₐ[R] B) {E : n → n → B} (hE : TauCeti.IsMatrixUnits E)
    (hφ : ∀ x a b, Commute (φ x) (E a b)) : Matrix n n A →ₐ[R] B where
  toFun M := ∑ a, ∑ b, φ (M a b) * E a b
  map_one' := by
    simp only [Matrix.one_apply, apply_ite φ, map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hE.sum_eq_one]
  map_mul' M N := by
    have key : ∀ a b c d, φ (M a b) * E a b * (φ (N c d) * E c d) =
        if b = c then φ (M a b) * φ (N c d) * E a d else 0 := by
      intro a b c d
      rw [mul_assoc, ← mul_assoc (E a b), ← (hφ (N c d) a b).eq, mul_assoc, hE.mul_eq]
      split_ifs <;> simp [mul_assoc]
    simp only [Finset.sum_mul, Finset.mul_sum, key, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Matrix.mul_apply, map_sum, map_mul]
    calc ∑ a, ∑ b, ∑ c, φ (M a c) * φ (N c b) * E a b
        = ∑ a, ∑ c, ∑ b, φ (M a c) * φ (N c b) * E a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, φ (M a c) * φ (N c b) * E a b := Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, φ (M a c) * φ (N c b) * E a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  map_zero' := by simp
  map_add' M N := by simp [add_mul, Finset.sum_add_distrib]
  commutes' r := by
    simp only [algebraMap_matrix_apply, apply_ite φ, AlgHom.commutes, map_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hE.sum_eq_one,
      mul_one]

variable (φ : A →ₐ[R] B) {E : n → n → B} (hE : TauCeti.IsMatrixUnits E)
  (hφ : ∀ x a b, Commute (φ x) (E a b))

theorem liftOfMatrixUnits_apply (M : Matrix n n A) :
    liftOfMatrixUnits φ hE hφ M = ∑ a, ∑ b, φ (M a b) * E a b :=
  (rfl)

/-- The lift sends a single-entry matrix to the image of its entry times the matrix unit. -/
@[simp]
theorem liftOfMatrixUnits_single (a b : n) (x : A) :
    liftOfMatrixUnits φ hE hφ (single a b x) = φ x * E a b := by
  simp [liftOfMatrixUnits_apply, single_apply, ite_and, apply_ite φ, ite_mul]

/-- The lift sends a diagonal matrix to the sum of the images of its entries times the diagonal
matrix units. -/
@[simp]
theorem liftOfMatrixUnits_diagonal (x : n → A) :
    liftOfMatrixUnits φ hE hφ (diagonal x) = ∑ a, φ (x a) * E a a := by
  simp only [liftOfMatrixUnits_apply, diagonal_apply, apply_ite φ, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The lift sends a scalar matrix to the image of the scalar. -/
theorem liftOfMatrixUnits_scalar (x : A) :
    liftOfMatrixUnits φ hE hφ (scalar n x) = φ x := by
  simp only [liftOfMatrixUnits_apply, scalar_apply, diagonal_apply, apply_ite φ, map_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum,
    hE.sum_eq_one, mul_one]

/-- An algebra map out of a matrix algebra is the lift of its values on scalar matrices and on
matrix units. -/
theorem eq_liftOfMatrixUnits (f : Matrix n n A →ₐ[R] B) (hφf : ∀ x, f (scalar n x) = φ x)
    (hEf : ∀ a b, f (single a b 1) = E a b) : f = liftOfMatrixUnits φ hE hφ :=
  algHom_ext (fun x ↦ by rw [hφf, liftOfMatrixUnits_scalar])
    (fun a b ↦ by rw [hEf, liftOfMatrixUnits_single, map_one, one_mul])

end Matrix

namespace TauCeti

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

namespace IsMatrixUnits

variable {A : Type*} [CommSemiring A] [Semiring R] [Algebra A R] {E : n → n → R}
  (hE : IsMatrixUnits E)

variable (A) in
/-- The `A`-algebra map `Mₙ(A) →ₐ[A] R`, `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`, of a complete system of matrix
units: the lift `Matrix.liftOfMatrixUnits` of the structure map `A →ₐ[A] R`. -/
def liftAlgHom : Matrix n n A →ₐ[A] R :=
  liftOfMatrixUnits (Algebra.ofId A R) hE fun x _ _ ↦ Algebra.commute_algebraMap_left x _

theorem liftAlgHom_apply (M : Matrix n n A) :
    hE.liftAlgHom A M = ∑ i, ∑ j, M i j • E i j :=
  (liftOfMatrixUnits_apply _ hE _ M).trans <| by simp only [Algebra.ofId_apply, Algebra.smul_def]

@[simp]
theorem liftAlgHom_single (i j : n) (a : A) : hE.liftAlgHom A (single i j a) = a • E i j :=
  (liftOfMatrixUnits_single _ hE _ i j a).trans (Algebra.smul_def a _).symm

end IsMatrixUnits

variable (n R) in
/-- Complete systems of `n × n` matrix units in an `A`-algebra `R` correspond to `A`-algebra
maps `Mₙ(A) →ₐ[A] R`: a system `E` gives `(aᵢⱼ) ↦ ∑ aᵢⱼ Eᵢⱼ`, and a map `φ` gives the images
`φ(Eᵢⱼ)` of the matrix units of `Mₙ(A)`. -/
def matrixUnitsEquivAlgHom (A : Type*) [CommSemiring A] [Semiring R] [Algebra A R] :
    {E : n → n → R // IsMatrixUnits E} ≃ (Matrix n n A →ₐ[A] R) where
  toFun E := E.property.liftAlgHom A
  invFun φ := ⟨fun i j ↦ φ (single i j 1), Matrix.isMatrixUnits_single_one.map φ⟩
  left_inv E := Subtype.ext <| funext₂ fun i j ↦ by simp
  right_inv φ := AlgHom.ext fun M ↦ by
    conv_rhs => rw [matrix_eq_sum_single M]
    simp only [IsMatrixUnits.liftAlgHom_apply, map_sum, ← map_smul, smul_single, smul_eq_mul,
      mul_one]

@[simp]
theorem matrixUnitsEquivAlgHom_apply (A : Type*) [CommSemiring A] [Semiring R] [Algebra A R]
    (E : {E : n → n → R // IsMatrixUnits E}) :
    matrixUnitsEquivAlgHom n R A E = E.property.liftAlgHom A := (rfl)

@[simp]
theorem coe_matrixUnitsEquivAlgHom_symm_apply (A : Type*) [CommSemiring A] [Semiring R]
    [Algebra A R] (φ : Matrix n n A →ₐ[A] R) :
    ((matrixUnitsEquivAlgHom n R A).symm φ : n → n → R) = fun i j ↦ φ (single i j 1) := (rfl)

end TauCeti
