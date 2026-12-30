/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Reversal

/-!
# The antitranspose on the general linear group

The antitranspose of a square matrix, its reflection in the antidiagonal (`Matrix.antitranspose`),
reverses products, so over a commutative semiring `R` it preserves invertibility and restricts to
an anti-involution of `GLₘ(R)`. If `R` is a ring, then on the upper-unitriangular group it is the
inverse followed by the reversal `TauCeti.UpperUnitriangularGroup.reversal`.

## Main definitions

* `Matrix.GeneralLinearGroup.antitranspose`: the antitranspose on `GLₘ(R)`.

## Main results

* `Matrix.GeneralLinearGroup.antitranspose_antitranspose`: it is an involution.
* `Matrix.GeneralLinearGroup.antitranspose_mul`: it reverses products.
* `Matrix.GeneralLinearGroup.antitranspose_inv`: it commutes with inversion.
* `Matrix.GeneralLinearGroup.antitranspose_coe_upperUnitriangularGroup`: its values on the
  upper-unitriangular group.
-/

public section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommSemiring R] {m : ℕ}

/-- The antitranspose of an invertible matrix, its reflection in the antidiagonal. -/
def antitranspose (g : GL (Fin m) R) : GL (Fin m) R where
  val := (g : Matrix (Fin m) (Fin m) R).antitranspose
  inv := ((g⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).antitranspose
  val_inv := by rw [← Matrix.antitranspose_mul, Units.inv_mul, Matrix.antitranspose_one]
  inv_val := by rw [← Matrix.antitranspose_mul, Units.mul_inv, Matrix.antitranspose_one]

/-- The matrix of the antitranspose of `g` is the antitranspose of the matrix of `g`. -/
@[simp]
theorem coe_antitranspose (g : GL (Fin m) R) :
    (antitranspose g : Matrix (Fin m) (Fin m) R) =
      (g : Matrix (Fin m) (Fin m) R).antitranspose :=
  (rfl)

/-- The antitranspose is an involution. -/
@[simp]
theorem antitranspose_antitranspose (g : GL (Fin m) R) : antitranspose (antitranspose g) = g :=
  Units.ext (by simp)

/-- The antitranspose reverses products. -/
theorem antitranspose_mul (g h : GL (Fin m) R) :
    antitranspose (g * h) = antitranspose h * antitranspose g :=
  Units.ext (by simp [Matrix.antitranspose_mul])

/-- The antitranspose fixes the identity. -/
@[simp]
theorem antitranspose_one : antitranspose (1 : GL (Fin m) R) = 1 :=
  Units.ext (by simp)

/-- The antitranspose commutes with inversion. -/
@[simp]
theorem antitranspose_inv (g : GL (Fin m) R) : antitranspose g⁻¹ = (antitranspose g)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by rw [← antitranspose_mul, inv_mul_cancel, antitranspose_one]

/-- On an upper-unitriangular matrix `u` the antitranspose is the reversal of `u⁻¹`. -/
theorem antitranspose_coe_upperUnitriangularGroup {R : Type*} [CommRing R]
    (u : upperUnitriangularGroup (Fin m) R) :
    antitranspose (u : GL (Fin m) R) = UpperUnitriangularGroup.reversal R m u⁻¹ :=
  Units.ext (by rw [UpperUnitriangularGroup.coe_reversal_eq_antitranspose]; simp)

end Matrix.GeneralLinearGroup
