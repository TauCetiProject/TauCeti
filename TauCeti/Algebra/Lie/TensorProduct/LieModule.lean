/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Tensor products of Lie modules

For Lie modules `M` and `N` over a Lie algebra `L`, the swap `m ⊗ n ↦ n ⊗ m` commutes with the
diagonal actions of `L`, so `TensorProduct.comm` is an isomorphism of Lie modules.

The tensor-hom adjunction `TensorProduct.LieModule.liftLie` identifies the homomorphisms of Lie
modules `M → Hom(N, P)` with the homomorphisms `M ⊗ N → P`. Its inverse is currying. Composed with
the swap, it also identifies the homomorphisms `N → Hom(M, P)` with the homomorphisms `M ⊗ N → P`.

An element `x` of `L` acts on `M ⊗ N` by `x ⊗ 1 + 1 ⊗ x`. These two endomorphisms commute, so if
`x` acts locally nilpotently on `M` and on `N`, then it acts locally nilpotently on `M ⊗ N`.

## Main definitions

* `TensorProduct.LieModule.comm`: the isomorphism of Lie modules `M ⊗ N ≃ N ⊗ M`.

## Main results

* `TensorProduct.LieModule.liftLie_symm_apply`: the inverse of the tensor-hom adjunction sends a
  homomorphism `g` to `m ↦ (n ↦ g (m ⊗ n))`.
* `TensorProduct.LieModule.toEnd_eq_rTensor_add_lTensor`: the action of `x` on `M ⊗ N` is
  `x ⊗ 1 + 1 ⊗ x`.
* `TensorProduct.LieModule.exists_pow_toEnd_apply_eq_zero`: local nilpotence of the action of an
  element passes to tensor products.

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

/-- **The diagonal action on a tensor product**: an element `x` of `L` acts on `M ⊗ N` by
`x ⊗ 1 + 1 ⊗ x`. -/
theorem toEnd_eq_rTensor_add_lTensor (x : L) :
    LieModule.toEnd R L (M ⊗[R] N) x =
      (LieModule.toEnd R L M x).rTensor N + (LieModule.toEnd R L N x).lTensor M :=
  TensorProduct.ext' fun m n ↦ by
    rw [LieModule.toEnd_apply_apply, lie_tmul_right, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply]

/-- **Local nilpotence passes to tensor products.** If an element `x` of `L` acts locally
nilpotently on `M` and on `N`, then it acts locally nilpotently on `M ⊗ N`. -/
theorem exists_pow_toEnd_apply_eq_zero {x : L}
    (hM : ∀ m : M, ∃ k : ℕ, (LieModule.toEnd R L M x ^ k) m = 0)
    (hN : ∀ n : N, ∃ k : ℕ, (LieModule.toEnd R L N x ^ k) n = 0) (t : M ⊗[R] N) :
    ∃ k : ℕ, (LieModule.toEnd R L (M ⊗[R] N) x ^ k) t = 0 := by
  rw [toEnd_eq_rTensor_add_lTensor]
  exact Module.End.exists_pow_rTensor_add_lTensor_apply_eq_zero hM hN t

end TensorProduct.LieModule
