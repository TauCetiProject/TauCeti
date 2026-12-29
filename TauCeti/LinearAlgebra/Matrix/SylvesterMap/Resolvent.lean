/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Algebra.Resolvent
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic

/-!
# The Sylvester map on products of resolvents

The circle and cycle formulas for the Sylvester equation use the same pointwise identity
over a commutative ring.
-/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The matrix resolvent is the nonsingular inverse of the shifted matrix. -/
theorem resolvent_eq_nonsing_inv {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (A : Matrix m m S) (z : R) : resolvent A z = (z • 1 - A)⁻¹ := by
  rw [resolvent, Algebra.algebraMap_eq_smul_one, nonsing_inv_eq_ringInverse]

/-- Off both spectra, the Sylvester map sends `(z I - A)⁻¹ C (z I - B)⁻¹` to
`(z I - A)⁻¹ C - C (z I - B)⁻¹`. -/
theorem sylvesterMap_resolvent_mul_mul_resolvent {R : Type*} [CommRing R]
    (A : Matrix m m R) (B : Matrix n n R)
    (C : Matrix m n R) {z : R} (hA : z ∈ resolventSet R A) (hB : z ∈ resolventSet R B) :
    sylvesterMap A B (resolvent A z * C * resolvent B z) =
      resolvent A z * C - C * resolvent B z := by
  -- `A (z I - A)⁻¹ = z (z I - A)⁻¹ - I` and `(z I - B)⁻¹ B = z (z I - B)⁻¹ - I`.
  have hA' : A * resolvent A z = z • resolvent A z - 1 := by
    rw [spectrum.smul_resolvent_eq_one_add_mul_resolvent hA, add_sub_cancel_left]
  have hB' : resolvent B z * B = z • resolvent B z - 1 := by
    rw [← (Commute.resolvent_right (Commute.refl B) z).eq,
      spectrum.smul_resolvent_eq_one_add_mul_resolvent hB, add_sub_cancel_left]
  rw [sylvesterMap_apply, Matrix.mul_assoc (_ * C), hB', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hA']
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  abel

end Matrix
