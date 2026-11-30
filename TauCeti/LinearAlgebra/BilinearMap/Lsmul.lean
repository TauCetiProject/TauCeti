/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Left scalar multiplication as a linear endomorphism

Bridges `LinearMap.lsmul` with Mathlib's pointwise submodule scalar multiplication:

* `TauCeti.map_lsmul_eq_smul`: the image of `N` under `LinearMap.lsmul A M a` is `a • N`.
* `TauCeti.range_lsmul_eq_smul_top`: the range of `LinearMap.lsmul A M a` is `a • ⊤`.
-/

public section

namespace TauCeti

section CommSemiring

open scoped Pointwise

variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- `aN`, written as the image of the submodule `N` under multiplication by `a`, is the pointwise
scalar multiple `a • N`. -/
theorem map_lsmul_eq_smul (N : Submodule A M) (a : A) :
    N.map (LinearMap.lsmul A M a) = a • N := by
  rw [Submodule.pointwise_smul_def]
  exact congrArg (fun f : M →ₗ[A] M => Submodule.map f N) (LinearMap.ext fun _ => rfl)

/-- `aM`, written as the range of multiplication by `a`, is the pointwise scalar multiple
`a • ⊤` that Mathlib's `QuotSMulTop` quotients by. -/
theorem range_lsmul_eq_smul_top (a : A) :
    LinearMap.range (LinearMap.lsmul A M a) = a • (⊤ : Submodule A M) := by
  rw [← map_lsmul_eq_smul, Submodule.map_top]

end CommSemiring

end TauCeti
