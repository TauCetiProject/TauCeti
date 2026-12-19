/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Equivariant maps into a tensor product

Let a monoid `G` act distributively on an `R`-module `M`, commuting with the scalars of `R`.
Mathlib lets `G` act on the left factor of `M ⊗[R] N` (`TensorProduct.leftDistribMulAction`).
For a fixed `n : N`, the map `m ↦ m ⊗ₜ n` is then a `G`-equivariant additive map
`M →+[G] M ⊗[R] N`. It is the equivariant form of Mathlib's linear map
`(TensorProduct.mk R M N).flip n`.

## Main definitions

* `TensorProduct.tmulDistribMulActionHom`: `m ↦ m ⊗ₜ n` as an equivariant additive map
  `M →+[G] M ⊗[R] N`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable (R G M : Type*) {N : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid M]
  [AddCommMonoid N] [Module R M] [Module R N] [DistribMulAction G M] [SMulCommClass R G M]

/-- **Tensoring with a fixed vector, as an equivariant map.** For a distributive action of `G` on
`M` commuting with `R`, the map `m ↦ m ⊗ₜ n` is a `G`-equivariant additive map
`M →+[G] M ⊗[R] N`, with `G` acting on the left factor of the tensor product. -/
noncomputable def tmulDistribMulActionHom (n : N) : M →+[G] M ⊗[R] N :=
  { ((TensorProduct.mk R M N).flip n).toAddMonoidHom with
    map_smul' := fun g m ↦ (smul_tmul' g m n).symm }

/-- The underlying function of `TensorProduct.tmulDistribMulActionHom R G M n` is
`m ↦ m ⊗ₜ n`. -/
theorem coe_tmulDistribMulActionHom (n : N) :
    ⇑(tmulDistribMulActionHom R G M n) = fun m ↦ m ⊗ₜ[R] n :=
  (rfl)

/-- `TensorProduct.tmulDistribMulActionHom R G M n` sends `m` to `m ⊗ₜ n`. -/
@[simp]
theorem tmulDistribMulActionHom_apply (n : N) (m : M) :
    tmulDistribMulActionHom R G M n m = m ⊗ₜ[R] n :=
  (rfl)

end TensorProduct
