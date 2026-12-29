/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import TauCeti.Algebra.Algebra.Resolvent

/-!
# The Sylvester map on products of resolvents

Over a commutative ring, for `z` in both resolvent sets, the Sylvester map `X ↦ A X - X B`
sends `(z I - A)⁻¹ C (z I - B)⁻¹` to `(z I - A)⁻¹ C - C (z I - B)⁻¹`
(`Matrix.sylvesterMap_resolvent_mul_mul_resolvent`). This is the pointwise step in
`Matrix.sylvesterMap_cycleIntegral`. Over `ℂ`, the integral of the product scaled by `(2πi)⁻¹`
solves `A X - X B = C` when the cycle avoids both spectra and winds once around each eigenvalue
of `A` and zero times around each eigenvalue of `B`.
-/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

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
