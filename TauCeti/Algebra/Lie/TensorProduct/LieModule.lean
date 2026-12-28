/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.LinearAlgebra.TensorProduct.Basic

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
* `LinearMap.tensorComponent_lie`: contracting the right factor of `⁅x, t⁆` against a
  linear functional.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §3, nos. 2 and 3.
-/

public section

open scoped TensorProduct

namespace TensorProduct.LieModule

open exteriorPower

variable {R L M N P : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]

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

/-- Contracting the right factor of `⁅x, t⁆` against a linear functional `φ`: the element `x` acts
on the contraction of `t`, and `φ` is composed with the action of `x` on the right factor. -/
theorem _root_.LinearMap.tensorComponent_lie (φ : N →ₗ[R] R) (x : L) (t : M ⊗[R] N) :
    LinearMap.tensorComponent φ ⁅x, t⁆ = ⁅x, LinearMap.tensorComponent φ t⁆ +
      LinearMap.tensorComponent (φ ∘ₗ LieModule.toEnd R L N x) t := by
  induction t with
  | tmul m n =>
    simp only [lie_tmul_right, map_add, LinearMap.tensorComponent_tmul, lie_smul,
      LinearMap.comp_apply, LieModule.toEnd_apply_apply]
  | add s t hs ht =>
    simp only [lie_add, map_add, hs, ht]
    abel

/-- The diagonal Lie action on the wedge of two module elements. -/
theorem lie_antisymmetrizeTwo_ιMulti (z : L) (x y : M) :
    ⁅z, antisymmetrizeTwo (ιMulti R 2 ![x, y])⁆ =
      antisymmetrizeTwo (ιMulti R 2 ![⁅z, x⁆, y]) +
        antisymmetrizeTwo (ιMulti R 2 ![x, ⁅z, y⁆]) := by
  simp only [antisymmetrizeTwo_ιMulti, lie_sub, lie_tmul_right]
  abel

/-- Bracketing the factors of an antisymmetrized tensor gives twice their bracket. -/
theorem toModuleHom_antisymmetrizeTwo_ιMulti (x y : L) :
    _root_.LieModule.toModuleHom R L L (antisymmetrizeTwo (ιMulti R 2 ![x, y])) =
      (2 : R) • ⁅x, y⁆ := by
  rw [antisymmetrizeTwo_ιMulti, map_sub, _root_.LieModule.toModuleHom_apply,
    _root_.LieModule.toModuleHom_apply, ← lie_skew x y]
  module

end TensorProduct.LieModule
