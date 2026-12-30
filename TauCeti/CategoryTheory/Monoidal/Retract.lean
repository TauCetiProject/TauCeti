/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Retract

/-!
# Tensor products of retracts

In a monoidal category the tensor product of a retract of `Y` with a retract of `Y'` is a retract
of `Y ⊗ Y'`.

## Main declarations

* `CategoryTheory.Retract.tensor`: the tensor product of two retracts.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Retract

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y X' Y' : C}

/-- The tensor product of a retract `X` of `Y` with a retract `X'` of `Y'`. -/
def tensor (r : Retract X Y) (r' : Retract X' Y') : Retract (X ⊗ X') (Y ⊗ Y') where
  i := r.i ⊗ₘ r'.i
  r := r.r ⊗ₘ r'.r
  retract := by rw [tensorHom_comp_tensorHom, r.retract, r'.retract, id_tensorHom_id]

@[simp]
theorem tensor_i (r : Retract X Y) (r' : Retract X' Y') : (r.tensor r').i = r.i ⊗ₘ r'.i := (rfl)

@[simp]
theorem tensor_r (r : Retract X Y) (r' : Retract X' Y') : (r.tensor r').r = r.r ⊗ₘ r'.r := (rfl)

end CategoryTheory.Retract
