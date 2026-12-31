/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct

/-!
# Tensor products of Lie modules

For Lie modules `M` and `N` over a Lie algebra `L`, the swap `m ⊗ n ↦ n ⊗ m` commutes with the
diagonal actions of `L`, so `TensorProduct.comm` is an isomorphism of Lie modules.

The tensor-hom adjunction `TensorProduct.LieModule.liftLie` identifies the homomorphisms of Lie
modules `M → Hom(N, P)` with the homomorphisms `M ⊗ N → P`. Its inverse is currying. Composed with
the swap, it also identifies the homomorphisms `N → Hom(M, P)` with the homomorphisms `M ⊗ N → P`.

## Main definitions

* `TensorProduct.LieModule.comm`: the isomorphism of Lie modules `M ⊗ N ≃ N ⊗ M`.

## Main results

* `TensorProduct.LieModule.liftLie_symm_apply`: the inverse of the tensor-hom adjunction sends a
  homomorphism `g` to `m ↦ (n ↦ g (m ⊗ n))`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §3, nos. 2 and 3.
-/

public section

open scoped TensorProduct

namespace TensorProduct.LieModule

variable {R L M N P : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

/-- If the second module has trivial action, the diagonal Lie action on
a pure tensor acts on the first factor alone. -/
@[simp high] -- Simplify before lie_tmul_right expands the diagonal action into a sum.
theorem lie_tmul_of_isTrivial_right [_root_.LieModule.IsTrivial L N] (x : L) (m : M) (n : N) :
    ⁅x, m ⊗ₜ[R] n⁆ = ⁅x, m⁆ ⊗ₜ[R] n := by
  rw [lie_tmul_right, trivial_lie_zero L N, TensorProduct.tmul_zero, add_zero]

variable (R L M N) in
/-- **The swap of the tensor factors of two Lie modules** is an isomorphism of Lie modules
`M ⊗ N ≃ N ⊗ M`. The underlying linear equivalence is `TensorProduct.comm`. -/
def comm : M ⊗[R] N ≃ₗ⁅R,L⁆ N ⊗[R] M :=
  { TensorProduct.comm R M N with
    map_lie' := fun {x t} ↦ by
      induction t with
      | tmul m n => simp [add_comm]
      | add s t hs ht => simp_all }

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

/-- The inverse of the tensor-hom adjunction is currying: a homomorphism `g : M ⊗ N → P` of Lie
modules corresponds to `m ↦ (n ↦ g (m ⊗ n))`. -/
@[simp]
theorem liftLie_symm_apply (g : M ⊗[R] N →ₗ⁅R,L⁆ P) (m : M) (n : N) :
    (liftLie R L M N P).symm g m n = g (m ⊗ₜ n) := by
  rw [← liftLie_apply, LinearEquiv.apply_symm_apply]

end TensorProduct.LieModule
