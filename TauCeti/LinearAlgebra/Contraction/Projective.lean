/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Injectivity of `dualTensorHom` for a projective codomain

`TauCeti.dualTensorHom_injective` shows that `dualTensorHom : Dual R M ⊗ N → (M →ₗ[R] N)` is
injective when `N` is projective, with no condition on `M`. In particular it is injective for all
vector spaces over a field. For `N` the fraction ring of `R`, which need not be projective, see
`TauCeti.dualTensorHom_injective_of_isFractionRing`.
-/

public section

open Module TensorProduct

namespace TauCeti

/-- **`dualTensorHom` into a projective module is injective**: over a commutative semiring `R`, a
tensor in `Dual R M ⊗ N` with `N` projective is determined by the linear map `M → N` it defines. -/
theorem dualTensorHom_injective (R M N : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Projective R N] :
    Function.Injective (dualTensorHom R M N) := fun s t h ↦
  tensor_eq_of_forall_tensorComponent_eq fun φ ↦ LinearMap.ext fun m ↦ by
    rw [LinearMap.tensorComponent_apply_eq_dualTensorHom,
      LinearMap.tensorComponent_apply_eq_dualTensorHom, h]

end TauCeti
