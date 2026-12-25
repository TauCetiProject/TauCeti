/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Representations of coproducts in a bialgebra

A complement to Mathlib's `Coalgebra.Repr`, the representations `Δ a = Σ a₁ ⊗ a₂` of a coproduct as
a finite sum of pure tensors.

* `Coalgebra.Repr.one`: the representation `Δ 1 = 1 ⊗ 1` in a bialgebra.
-/

public section

open scoped TensorProduct

namespace Coalgebra

variable (R : Type*) [CommSemiring R]

/-- The representation `Δ 1 = 1 ⊗ 1` in a bialgebra. -/
def Repr.one (A : Type*) [Semiring A] [Bialgebra R A] : Repr R (1 : A) Unit where
  index := {()}
  left _ := 1
  right _ := 1
  eq := by simp [Algebra.TensorProduct.one_def]

variable (A : Type*) [Semiring A] [Bialgebra R A]

@[simp]
theorem Repr.one_index : (Repr.one R A).index = {()} := (rfl)

@[simp]
theorem Repr.one_left (i : Unit) : (Repr.one R A).left i = 1 := (rfl)

@[simp]
theorem Repr.one_right (i : Unit) : (Repr.one R A).right i = 1 := (rfl)

end Coalgebra
