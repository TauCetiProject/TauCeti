/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The integral matrix of an endomorphism of `ℤ × ℤ`

An endomorphism `f` of `ℤ × ℤ`, written multiplicatively as
`Multiplicative ℤ × Multiplicative ℤ`, is determined by the images of the generators `(1, 0)` and
`(0, 1)`: it is multiplication by the integral matrix `TauCeti.prodIntEndMatrix f` whose columns
are these images (`TauCeti.apply_eq_prodIntEndMatrix_mul`), and `f ↦ prodIntEndMatrix f` is
multiplicative. So an automorphism of `ℤ × ℤ` is multiplication by an invertible integral matrix
(`TauCeti.prodIntAutGL`).

## Main definitions

* `TauCeti.prodIntEndMatrix`: the integral matrix of an endomorphism of `ℤ × ℤ`.
* `TauCeti.prodIntAutGL`: the invertible integral matrix of an automorphism of `ℤ × ℤ`, as a group
  homomorphism `Aut(ℤ × ℤ) →* GL₂(ℤ)`.

## Main results

* `TauCeti.apply_eq_prodIntEndMatrix_mul`: an endomorphism of `ℤ × ℤ` is multiplication by its
  matrix.
* `TauCeti.prodIntEndMatrix_comp`: the matrix of a composite is the product of the matrices.
-/

public section

open Multiplicative

namespace TauCeti

/-- The **matrix of an endomorphism** `f` of `ℤ × ℤ`, written multiplicatively: its columns are
the images of the generators `(1, 0)` and `(0, 1)`. -/
def prodIntEndMatrix
    (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  !![toAdd (f (ofAdd 1, 1)).1, toAdd (f (1, ofAdd 1)).1;
    toAdd (f (ofAdd 1, 1)).2, toAdd (f (1, ofAdd 1)).2]

section Entries

variable (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ)

@[simp]
theorem prodIntEndMatrix_zero_zero : prodIntEndMatrix f 0 0 = toAdd (f (ofAdd 1, 1)).1 := by
  simp [prodIntEndMatrix]

@[simp]
theorem prodIntEndMatrix_zero_one : prodIntEndMatrix f 0 1 = toAdd (f (1, ofAdd 1)).1 := by
  simp [prodIntEndMatrix]

@[simp]
theorem prodIntEndMatrix_one_zero : prodIntEndMatrix f 1 0 = toAdd (f (ofAdd 1, 1)).2 := by
  simp [prodIntEndMatrix]

@[simp]
theorem prodIntEndMatrix_one_one : prodIntEndMatrix f 1 1 = toAdd (f (1, ofAdd 1)).2 := by
  simp [prodIntEndMatrix]

end Entries

/-- **An endomorphism of `ℤ × ℤ` is multiplication by its matrix.** -/
theorem apply_eq_prodIntEndMatrix_mul
    (f : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ)
    (x : Multiplicative ℤ × Multiplicative ℤ) :
    f x = (ofAdd (prodIntEndMatrix f 0 0 * toAdd x.1 + prodIntEndMatrix f 0 1 * toAdd x.2),
      ofAdd (prodIntEndMatrix f 1 0 * toAdd x.1 + prodIntEndMatrix f 1 1 * toAdd x.2)) := by
  have hx : x = (ofAdd 1, 1) ^ toAdd x.1 * (1, ofAdd 1) ^ toAdd x.2 := by
    ext <;> simp [← ofAdd_zsmul]
  conv_lhs => rw [hx, map_mul, map_zpow, map_zpow]
  ext <;> simp <;> ring

/-- The matrix of the identity is `1`. -/
@[simp]
theorem prodIntEndMatrix_id : prodIntEndMatrix (MonoidHom.id _) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of a composite is the product of the matrices. -/
theorem prodIntEndMatrix_comp
    (f g : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ) :
    prodIntEndMatrix (f.comp g) = prodIntEndMatrix f * prodIntEndMatrix g := by
  have h₁ := apply_eq_prodIntEndMatrix_mul f (g (ofAdd 1, 1))
  have h₂ := apply_eq_prodIntEndMatrix_mul f (g (1, ofAdd 1))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]

/-- The invertible matrix of an automorphism of `ℤ × ℤ`, as a group homomorphism
`Aut(ℤ × ℤ) →* GL₂(ℤ)`. -/
def prodIntAutGL : MulAut (Multiplicative ℤ × Multiplicative ℤ) →* GL (Fin 2) ℤ where
  toFun ψ :=
    { val := prodIntEndMatrix ψ.toMonoidHom
      inv := prodIntEndMatrix ψ.symm.toMonoidHom
      val_inv := by
        rw [← prodIntEndMatrix_comp, ← prodIntEndMatrix_id]
        exact congrArg prodIntEndMatrix (MonoidHom.ext ψ.apply_symm_apply)
      inv_val := by
        rw [← prodIntEndMatrix_comp, ← prodIntEndMatrix_id]
        exact congrArg prodIntEndMatrix (MonoidHom.ext ψ.symm_apply_apply) }
  map_one' := Units.ext prodIntEndMatrix_id
  map_mul' ψ ψ' := Units.ext (prodIntEndMatrix_comp ψ.toMonoidHom ψ'.toMonoidHom)

@[simp]
theorem coe_prodIntAutGL (ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ)) :
    (prodIntAutGL ψ : Matrix (Fin 2) (Fin 2) ℤ) = prodIntEndMatrix ψ.toMonoidHom :=
  (rfl)

end TauCeti
