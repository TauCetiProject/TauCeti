/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct

/-!
# Pure tensors as a bilinear map, and restricted scalars

Let `H` be a bialgebra over a commutative semiring `R`, and let `M` and `N` be `H`-modules. This
file gives the pure tensors of the `H`-module `M ⊗ N` (`TauCeti.BialgebraModule.Tensor`) as an
`R`-bilinear map. If `O` is a commutative semiring and `R` is an `O`-algebra, then `M ⊗ N` is an
`O`-module along `O → R`. This structure is an instance in the scope
`TauCeti.BialgebraModule.Tensor.RestrictScalars`. In that scope the bilinear map can be restricted
to `O`, and `Submodule.map₂` applies to `O`-submodules of `M` and `N`.

## Main definitions

* `TauCeti.BialgebraModule.Tensor.mk`: the `R`-bilinear map `(m, n) ↦ m ⊗ n`.
* `TauCeti.BialgebraModule.Tensor.RestrictScalars.module`: the `O`-module structure on `M ⊗ N` along
  `O → R`.

## Main results

* `TauCeti.BialgebraModule.Tensor.isTensorProduct_mk`: the `H`-module `M ⊗ N` with the map
  `(m, n) ↦ m ⊗ n` is a tensor product over `R`.
-/

public section

namespace TauCeti.BialgebraModule.Tensor

variable (R H M N : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]
  [AddCommMonoid N] [Module R N] [Module H N] [IsScalarTower R H N]

/-- The pure tensors of the `H`-module `M ⊗ N`, as an `R`-bilinear map. This is
`TensorProduct.mk` for `TauCeti.BialgebraModule.Tensor`. -/
noncomputable def mk : M →ₗ[R] N →ₗ[R] Tensor R H M N :=
  (TensorProduct.mk R M N).compr₂ (tensorEquiv R H M N).symm.toLinearMap

@[simp]
theorem mk_apply (m : M) (n : N) : mk R H M N m n = tmul R H m n := by
  simp [mk]

/-- The pure tensors make the `H`-module `M ⊗ N` a tensor product of the `R`-modules `M` and
`N`. -/
theorem isTensorProduct_mk : IsTensorProduct (mk R H M N) :=
  .of_equiv (tensorEquiv R H M N).symm fun m n => by simp

namespace RestrictScalars

variable {O : Type*} [CommSemiring O] [Algebra O R]

/-- For an `O`-algebra `R`, the `H`-module `M ⊗ N` is an `O`-module along `O → R`.

This is an instance only in the scope `TauCeti.BialgebraModule.Tensor.RestrictScalars`. It must not
be a global one: if `R` is also an algebra over `O = H`, then `H` acts on `M ⊗ N` through its
coproduct, and in general this differs from the action along `H → R`. The priority is low, so that
also in the scope the existing instances are found first, for example for `O = H`, for `O = R` and
for natural numbers. -/
noncomputable scoped instance (priority := low) module : Module O (Tensor R H M N) :=
  Module.compHom _ (algebraMap O R)

/-- The action of `O` along `O → R` is compatible with the action of `R`. -/
scoped instance (priority := low) isScalarTower : IsScalarTower O R (Tensor R H M N) :=
  .of_compHom O R _

end RestrictScalars

end TauCeti.BialgebraModule.Tensor
