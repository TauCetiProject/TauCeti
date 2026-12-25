/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Subalgebra

/-!
# The comultiplication of a Hopf subalgebra under linear maps

For a Hopf subalgebra `A` of `H`, the comultiplication of `A` is the restriction of that of `H`
(`Subalgebra.IsHopfSubalgebra.map_val_comulAlgHom`). This file states this for the inclusion as a
linear map and for linear maps on `H` restricted to `A`, so that such maps can be applied to the
comultiplication of an element of `A` inside `H ⊗ H`.

## Main results

* `Subalgebra.IsHopfSubalgebra.map_val_toLinearMap_comulAlgHom`: the comultiplication of `A`,
  mapped to `H ⊗ H` by the linear inclusion, is that of `H`.
* `Subalgebra.IsHopfSubalgebra.map_comp_val_comulAlgHom`: linear maps on `H`, restricted to `A` and
  applied to the two legs of its comultiplication, give their value on that of `H`.
-/

public section

open scoped TensorProduct

namespace Subalgebra.IsHopfSubalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] {A : Subalgebra R H}
  (hA : A.IsHopfSubalgebra) [Module.Flat R H] [Module.Flat R A]
include hA

/-- `map_val_comulAlgHom` for the tensor square of the inclusion as a linear map. -/
theorem map_val_toLinearMap_comulAlgHom (x : A) :
    TensorProduct.map A.val.toLinearMap A.val.toLinearMap (hA.comulAlgHom x) =
      Coalgebra.comul (R := R) (x : H) := by
  have h := hA.map_val_comulAlgHom x
  rwa [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] at h

/-- Restrictions to a Hopf subalgebra of linear maps on `H`, applied to the two legs of its
comultiplication, are the linear maps applied to the comultiplication of `H`. -/
theorem map_comp_val_comulAlgHom {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] (φ : H →ₗ[R] M) (ψ : H →ₗ[R] N) (x : A) :
    TensorProduct.map (φ ∘ₗ A.val.toLinearMap) (ψ ∘ₗ A.val.toLinearMap) (hA.comulAlgHom x) =
      TensorProduct.map φ ψ (Coalgebra.comul (R := R) (x : H)) := by
  rw [TensorProduct.map_comp, LinearMap.comp_apply, hA.map_val_toLinearMap_comulAlgHom]

end Subalgebra.IsHopfSubalgebra
