/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Injectivity of `dualTensorHom` for a free codomain

`TauCeti.dualTensorHom_injective` shows that `dualTensorHom : Dual R M ⊗ N → (M →ₗ[R] N)` is
injective when `N` is free, with no condition on `M`. In particular it is injective for all vector
spaces over a field. For `N` the fraction ring of `R`, which need not be free, see
`TauCeti.dualTensorHom_injective_of_isFractionRing`.
-/

public section

open Module TensorProduct

namespace TauCeti

/-- **`dualTensorHom` into a free module is injective**: over a commutative semiring `R`, a tensor
in `Dual R M ⊗ N` with `N` free is determined by the linear map `M → N` it defines. -/
theorem dualTensorHom_injective (R M N : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Free R N] :
    Function.Injective (dualTensorHom R M N) := by
  classical
  let b := Free.chooseBasis R N
  have h (t : Dual R M ⊗[R] N) (i) (m : M) :
      b.repr (dualTensorHom R M N t m) i = equivFinsuppOfBasisRight b t i m := by
    induction t using TensorProduct.inductionOn with
    | tmul l n => simp [mul_comm]
    | add s t hs ht => simp [hs, ht]
  refine fun s t hst ↦ (equivFinsuppOfBasisRight b).injective ?_
  ext i m
  rw [← h, ← h, hst]

end TauCeti
