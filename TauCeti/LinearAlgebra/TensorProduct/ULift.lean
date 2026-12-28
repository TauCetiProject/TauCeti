/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Lowering a tensor product of universe lifts

Mathlib's `TensorProduct.AlgebraTensorModule.uliftEquiv` identifies `ULift (M ⊗[S] N)` with
`ULift M ⊗[ULift S] ULift N`. This file composes its inverse with `ULift.moduleEquiv` and views
the result over the lifted scalar ring, giving a `ULift S`-linear equivalence
`ULift M ⊗[ULift S] ULift N ≃ M ⊗[S] N`.

## Main definitions

* `TauCeti.tensorProductULiftEquiv`: the lowering equivalence.
* `TauCeti.tensorProductULiftEquiv_tmul`: it lowers both factors of a pure tensor.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe uS uM uN uLift

variable {S : Type uS} {M : Type uM} {N : Type uN}
  [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N] [Module S M] [Module S N]

/-- Lower a tensor product of universe lifts, as a linear equivalence over the lifted scalars:
the inverse of Mathlib's `uliftEquiv` followed by `ULift.moduleEquiv`. -/
noncomputable def tensorProductULiftEquiv :
    ULift.{uLift} M ⊗[ULift.{uLift} S] ULift.{uLift} N ≃ₗ[ULift.{uLift} S] M ⊗[S] N :=
  let e₁ : ULift.{uLift} M ⊗[ULift.{uLift} S] ULift.{uLift} N ≃ₗ[S] ULift.{uLift} (M ⊗[S] N) :=
    (TensorProduct.AlgebraTensorModule.uliftEquiv S S M N).symm
  (e₁.trans ULift.moduleEquiv).restrictScalars (ULift.{uLift} S)

/-- The lowering equivalence sends a pure tensor to the tensor of the lowered factors. -/
@[simp]
theorem tensorProductULiftEquiv_tmul (a : ULift.{uLift} M) (b : ULift.{uLift} N) :
    tensorProductULiftEquiv.{uS, uM, uN, uLift} (S := S) (a ⊗ₜ[ULift.{uLift} S] b) =
      a.down ⊗ₜ[S] b.down :=
  TensorProduct.AlgebraTensorModule.down_uliftEquiv_symm_tmul.{uS, uS, uM, uN,
    uLift, uLift, uLift, uLift} S S a b

end TauCeti
