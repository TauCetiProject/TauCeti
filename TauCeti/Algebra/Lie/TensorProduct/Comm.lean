/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct

/-!
# The swap of a tensor product of Lie modules

For Lie modules `M` and `N` over a Lie algebra `L`, the swap `m ⊗ n ↦ n ⊗ m` commutes with the
diagonal actions of `L`, so `TensorProduct.comm` is an isomorphism of Lie modules. Together with
the tensor-hom adjunction `TensorProduct.LieModule.liftLie`, which curries in the first variable, it
gives the adjunction in the second variable.

## Main definitions

* `TensorProduct.LieModule.comm`: the isomorphism of Lie modules `M ⊗ N ≃ N ⊗ M`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §3, no. 2.
-/

public section

open scoped TensorProduct

namespace TensorProduct.LieModule

variable (R L M N : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- **The swap of the tensor factors of two Lie modules** is an isomorphism of Lie modules
`M ⊗ N ≃ N ⊗ M`. The underlying linear equivalence is `TensorProduct.comm`. -/
def comm : M ⊗[R] N ≃ₗ⁅R,L⁆ N ⊗[R] M :=
  { TensorProduct.comm R M N with
    map_lie' := fun {x t} ↦ by
      change TensorProduct.comm R M N ⁅x, t⁆ = ⁅x, TensorProduct.comm R M N t⁆
      induction t with
      | tmul m n => simp [add_comm]
      | add s t hs ht => rw [lie_add, map_add, hs, ht, map_add, lie_add] }

variable {R L M N}

@[simp]
theorem toLinearEquiv_comm : (comm R L M N).toLinearEquiv = TensorProduct.comm R M N :=
  (rfl)

@[simp]
theorem comm_tmul (m : M) (n : N) : comm R L M N (m ⊗ₜ n) = n ⊗ₜ m :=
  (rfl)

@[simp]
theorem comm_symm : (comm R L M N).symm = comm R L N M :=
  (rfl)

@[simp]
theorem comm_comm (t : M ⊗[R] N) : comm R L N M (comm R L M N t) = t :=
  (comm R L M N).symm_apply_apply t

end TensorProduct.LieModule
