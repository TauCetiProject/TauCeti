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
@[expose, simps]
def Repr.one (A : Type*) [Semiring A] [Bialgebra R A] : Repr R (1 : A) Unit where
  index := {()}
  left _ := 1
  right _ := 1
  eq := by simp [Algebra.TensorProduct.one_def]

end Coalgebra
