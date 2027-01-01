/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.Dual.Basic

/-!
# Evaluating pulled-back functionals

Evaluating the pullback of a functional along a linear map `f` is evaluating the functional at the
image under `f`. For the vectors of a module this is `Module.Dual.eval_comp_dualMap`, in
`TauCeti.LinearAlgebra.Dual.Basic`. This file proves it for the vectors of a scalar extension.

## Main results

* `Module.Dual.flip_baseChange_comp_dualMap`: for `z : A ⊗[R] M`, evaluation at `z` after the dual
  map of `f` is evaluation at the image of `z`.
-/

public section

open scoped TensorProduct

namespace Module.Dual

/-- Evaluating the pullback of a functional along `f` at a vector `z` of the scalar extension
`A ⊗[R] M` is evaluating the functional at the image of `z`. -/
@[simp]
theorem flip_baseChange_comp_dualMap {R M N A : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [CommSemiring A] [Algebra R A] (f : M →ₗ[R] N)
    (z : A ⊗[R] M) :
    (baseChange A).flip z ∘ₗ f.dualMap = (baseChange A).flip (f.baseChange A z) := by
  ext φ
  induction z using TensorProduct.inductionOn with
  | tmul a m => simp
  | add z w hz hw => simpa using congrArg₂ (· + ·) hz hw

end Module.Dual
