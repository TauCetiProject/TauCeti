/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Data.Finsupp.Laurent

/-!
# Kronecker products for finitely supported Laurent families

`Finsupp.laurentKronecker` convolves the coefficients of two Laurent families of matrices.
-/

public noncomputable section

open scoped Kronecker

namespace Finsupp

variable {R m n : Type*}

private def laurentKroneckerPairing {m' n' : Type*} [NonUnitalNonAssocSemiring R] :
    Matrix m n R →+ Matrix m' n' R →+ Matrix (m × m') (n × n') R where
  toFun A := { toFun := fun B ↦ A ⊗ₖ B
               map_zero' := Matrix.kronecker_zero _
               map_add' := Matrix.kronecker_add A }
  map_zero' := AddMonoidHom.ext fun B ↦ Matrix.zero_kronecker B
  map_add' A B := AddMonoidHom.ext fun C ↦ Matrix.add_kronecker A B C

@[simp] private theorem laurentKroneckerPairing_apply {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (B : Matrix m' n' R) : laurentKroneckerPairing A B = A ⊗ₖ B := (rfl)

/-- Kronecker product of finitely supported Laurent families of matrices: the coefficient family
of the Kronecker product of the corresponding Laurent polynomial matrices. -/
def laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) : ℤ →₀ Matrix (m × m') (n × n') R :=
  laurentConv laurentKroneckerPairing F G

theorem laurentKronecker_def {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) :
    F.laurentKronecker G =
      F.sum fun i A ↦ G.sum fun j B ↦ single (i + j) (A ⊗ₖ B) := by
  simp only [laurentKronecker, laurentConv_def, laurentKroneckerPairing_apply]

/-- Formula for the degree-`k` matrix coefficient of the Laurent Kronecker product. -/
theorem laurentKronecker_apply {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) (k : ℤ) :
    F.laurentKronecker G k = ∑ i ∈ F.support, F i ⊗ₖ G (k - i) := by
  simpa only [laurentKronecker, laurentKroneckerPairing_apply] using
    laurentConv_apply laurentKroneckerPairing F G k

/-- The Laurent Kronecker product of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentKronecker_single_single {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix m' n' R) :
    (single i A).laurentKronecker (single j B) = single (i + j) (A ⊗ₖ B) := by
  simpa only [laurentKronecker, laurentKroneckerPairing_apply] using
    laurentConv_single_single laurentKroneckerPairing i j A B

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

end Finsupp
