/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Data.Finsupp.Laurent

/-!
# Laurent convolution and Kronecker products of matrix families

`Finsupp.laurentMul` and `Finsupp.laurentKronecker` specialize `Finsupp.laurentConv` to matrix
multiplication and Kronecker products on finitely supported Laurent families `ℤ →₀ Matrix m n R`
over any semiring. Both products vanish on `0` on either side, distribute over addition, and carry
Laurent monomials to Laurent monomials; `Finsupp.laurentMul` is associative and unital with unit
`Finsupp.single 0 1`.

## Main declarations

* `Finsupp.laurentMul`: convolution of finitely supported Laurent matrix families.
* `Finsupp.laurentKronecker`: Kronecker product of finitely supported Laurent matrix families.
-/

public noncomputable section

open scoped Kronecker

namespace Finsupp

variable {R m n l : Type*}

/-- Convolution of finitely supported Laurent families of matrices: the coefficient family of the
product of the corresponding Laurent polynomial matrices. -/
def laurentMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) : ℤ →₀ Matrix m l R :=
  laurentConv
    { toFun A := { toFun := (A * ·), map_zero' := Matrix.mul_zero A, map_add' := Matrix.mul_add A }
      map_zero' := AddMonoidHom.ext Matrix.zero_mul
      map_add' A B := AddMonoidHom.ext (Matrix.add_mul A B) } F G

/-- Formula for the degree-`k` matrix coefficient of the Laurent convolution `F.laurentMul G`. -/
theorem laurentMul_apply [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (k : ℤ) :
    F.laurentMul G k = ∑ i ∈ F.support, F i * G (k - i) :=
  laurentConv_apply _ F G k

/-- Kronecker product of finitely supported Laurent families of matrices: the coefficient family
of the Kronecker product of the corresponding Laurent polynomial matrices. -/
def laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) : ℤ →₀ Matrix (m × m') (n × n') R :=
  laurentConv
    { toFun A :=
        { toFun := (A ⊗ₖ ·), map_zero' := Matrix.kronecker_zero A
          map_add' := Matrix.kronecker_add A }
      map_zero' := AddMonoidHom.ext Matrix.zero_kronecker
      map_add' A B := AddMonoidHom.ext (Matrix.add_kronecker A B) } F G

/-- Formula for the degree-`k` matrix coefficient of the Laurent Kronecker product. -/
theorem laurentKronecker_apply {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) (k : ℤ) :
    F.laurentKronecker G k = ∑ i ∈ F.support, F i ⊗ₖ G (k - i) :=
  laurentConv_apply _ F G k

/-- The Laurent Kronecker product of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentKronecker_single_single {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix m' n' R) :
    (single i A).laurentKronecker (single j B) = single (i + j) (A ⊗ₖ B) :=
  laurentConv_single_single _ i j A B

/-- Laurent Kronecker product with `0` on the left vanishes. -/
@[simp] theorem zero_laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (G : ℤ →₀ Matrix m' n' R) :
    (0 : ℤ →₀ Matrix m n R).laurentKronecker G = 0 :=
  zero_laurentConv _ G

/-- Laurent Kronecker product with `0` on the right vanishes. -/
@[simp] theorem laurentKronecker_zero {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) :
    F.laurentKronecker (0 : ℤ →₀ Matrix m' n' R) = 0 :=
  laurentConv_zero _ F

/-- The Laurent Kronecker product distributes over addition on the right. -/
theorem laurentKronecker_add {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G H : ℤ →₀ Matrix m' n' R) :
    F.laurentKronecker (G + H) = F.laurentKronecker G + F.laurentKronecker H :=
  laurentConv_add _ F G H

/-- The Laurent Kronecker product distributes over addition on the left. -/
theorem add_laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F G : ℤ →₀ Matrix m n R) (H : ℤ →₀ Matrix m' n' R) :
    (F + G).laurentKronecker H = F.laurentKronecker H + G.laurentKronecker H :=
  add_laurentConv _ F G H

/-- The Laurent convolution of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentMul_single_single [NonUnitalNonAssocSemiring R] [Fintype n]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix n l R) :
    (single i A).laurentMul (single j B) = single (i + j) (A * B) :=
  laurentConv_single_single _ i j A B

/-- Laurent convolution with `0` on the left vanishes. -/
@[simp] theorem zero_laurentMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (G : ℤ →₀ Matrix n l R) :
    (0 : ℤ →₀ Matrix m n R).laurentMul G = 0 :=
  zero_laurentConv _ G

/-- Laurent convolution with `0` on the right vanishes. -/
@[simp] theorem laurentMul_zero [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) :
    F.laurentMul (0 : ℤ →₀ Matrix n l R) = 0 :=
  laurentConv_zero _ F

/-- Laurent convolution distributes over addition on the right. -/
theorem laurentMul_add [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G H : ℤ →₀ Matrix n l R) :
    F.laurentMul (G + H) = F.laurentMul G + F.laurentMul H :=
  laurentConv_add _ F G H

/-- Laurent convolution distributes over addition on the left. -/
theorem add_laurentMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F G : ℤ →₀ Matrix m n R) (H : ℤ →₀ Matrix n l R) :
    (F + G).laurentMul H = F.laurentMul H + G.laurentMul H :=
  add_laurentConv _ F G H

/-- Laurent convolution is associative. -/
theorem laurentMul_assoc {p : Type*} [NonUnitalSemiring R] [Fintype n] [Fintype l]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (H : ℤ →₀ Matrix l p R) :
    (F.laurentMul G).laurentMul H = F.laurentMul (G.laurentMul H) :=
  laurentConv_assoc _ _ _ _ Matrix.mul_assoc F G H

/-- The family `single 0 1` is a right unit for Laurent convolution. -/
@[simp] theorem laurentMul_single_zero_one [NonAssocSemiring R] [Fintype n] [DecidableEq n]
    (F : ℤ →₀ Matrix m n R) : F.laurentMul (single 0 1) = F := by
  induction F using induction_linear with
  | zero => exact zero_laurentMul _
  | add F₁ F₂ h₁ h₂ => rw [add_laurentMul, h₁, h₂]
  | single i A => rw [laurentMul_single_single, add_zero, Matrix.mul_one]

/-- The family `single 0 1` is a left unit for Laurent convolution. -/
@[simp] theorem single_zero_one_laurentMul [NonAssocSemiring R] [Fintype m] [DecidableEq m]
    (F : ℤ →₀ Matrix m n R) : (single 0 1).laurentMul F = F := by
  induction F using induction_linear with
  | zero => exact laurentMul_zero _
  | add F₁ F₂ h₁ h₂ => rw [laurentMul_add, h₁, h₂]
  | single i A => rw [laurentMul_single_single, zero_add, Matrix.one_mul]

end Finsupp
