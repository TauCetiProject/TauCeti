/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Regular.SMul

/-!
# Universe lifts of linear maps

An `S`-linear map `f : M →ₗ[S] N` transports along `ULift.moduleEquiv` to a `ULift S`-linear map
`ULift M →ₗ[ULift S] ULift N`, the linear analogue of Mathlib's `AlgHom.ulift`.

An `S`-module `M` is also a module over `ULift S`, without lifting `M`. It is finite or torsion-free
over `ULift S` if it is so over `S`. A linear map over `S` is linear over `ULift S` by
`LinearMap.restrictScalars`.

## Main definitions

* `LinearMap.ulift`: the transported linear map.
* `LinearMap.down_ulift_apply`: it acts by `f` on the lowered element.

## Main results

* `TauCeti.Module.finite_ulift_left`, `TauCeti.Module.isTorsionFree_ulift_left`: a finite or
  torsion-free `S`-module is finite or torsion-free over `ULift S`.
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

namespace TauCeti.Module

variable {S : Type uS} {M : Type uM} [Semiring S] [AddCommMonoid M] [Module S M]

/-- A finite `S`-module is finite over the lift of `S` to a higher universe. -/
instance finite_ulift_left [Module.Finite S M] : Module.Finite (ULift.{w} S) M :=
  .of_restrictScalars_finite S _ _

/-- A torsion-free `S`-module is torsion-free over the lift of `S` to a higher universe. -/
instance isTorsionFree_ulift_left [Module.IsTorsionFree S M] :
    Module.IsTorsionFree (ULift.{w} S) M :=
  .comap ULift.ringEquiv (fun r ↦ (isRegular_map_iff ULift.ringEquiv r).2)
    fun r x ↦ (ULift.smul_def r x).symm

end TauCeti.Module
