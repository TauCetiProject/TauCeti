/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Universe lifts of linear maps

An `S`-linear map `f : M →ₗ[S] N` transports along `ULift.moduleEquiv` to a `ULift S`-linear map
`ULift M →ₗ[ULift S] ULift N`, the linear analogue of Mathlib's `AlgHom.ulift`.

## Main definitions

* `LinearMap.ulift`: the transported linear map.
* `LinearMap.down_ulift_apply`: it acts by `f` on the lowered element.
-/

public section

universe uS uM uN w

namespace LinearMap

variable {S : Type uS} {M : Type uM} {N : Type uN} [Semiring S] [AddCommMonoid M]
  [AddCommMonoid N] [Module S M] [Module S N]

/-- Transport a linear map along the universe lifts of its scalars, source and target. -/
noncomputable def ulift (f : M →ₗ[S] N) : ULift.{w} M →ₗ[ULift.{w} S] ULift.{w} N :=
  (ULift.moduleEquiv : ULift.{w} N ≃ₗ[ULift.{w} S] N).symm.toLinearMap ∘ₗ
    f.restrictScalars (ULift.{w} S) ∘ₗ
    (ULift.moduleEquiv : ULift.{w} M ≃ₗ[ULift.{w} S] M).toLinearMap

/-- The transported linear map acts by the original map on the lowered element. -/
@[simp]
theorem down_ulift_apply (f : M →ₗ[S] N) (x : ULift.{w} M) :
    (f.ulift.{uS, uM, uN, w} x).down = f x.down := (rfl)

end LinearMap
