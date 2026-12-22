/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Module

/-!
# The flip and change of algebras for the action of `A ⊗ B` on `M ⊗ N`

`BialgebraModule.tensorPairAction` is the action of `A ⊗[R] B` on `M ⊗[R] N` assembled from an
action of `A` on `M` and an action of `B` on `N`. A pure tensor `a ⊗ b` acts as the tensor product
of the two actions. It follows that the flips `M ⊗ N ≃ N ⊗ M` and `A ⊗ B ≃ B ⊗ A` are compatible
with the actions, and that the action can be computed after mapping `A` and `B` to other algebras
through which they act.

## Main results

* `TauCeti.BialgebraModule.tensorPairAction_tmul_eq_map`: the action of a pure tensor.
* `TauCeti.BialgebraModule.comm_tensorPairAction`: compatibility with the flips.
* `TauCeti.BialgebraModule.tensorPairAction_map`: change of algebras.
-/

public section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

variable (R : Type*) {A B : Type*} (M N : Type*) [CommSemiring R]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]

/-- A pure tensor `a ⊗ b` acts as the tensor product of the actions of `a` and `b`. -/
theorem tensorPairAction_tmul_eq_map (a : A) (b : B) :
    tensorPairAction R M N (a ⊗ₜ[R] b) =
      TensorProduct.map (Algebra.lsmul R R M a) (Algebra.lsmul R R N b) :=
  TensorProduct.ext' fun m n => by
    rw [tensorPairAction_tmul, TensorProduct.map_tmul, Algebra.lsmul_coe, Algebra.lsmul_coe]

/-- The flip of `M ⊗ N` intertwines the action of `t : A ⊗ B` with the action on `N ⊗ M` of the
flip of `t`. -/
theorem comm_tensorPairAction (t : A ⊗[R] B) (x : M ⊗[R] N) :
    TensorProduct.comm R M N (tensorPairAction R M N t x) =
      tensorPairAction R N M (TensorProduct.comm R A B t) (TensorProduct.comm R M N x) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]
  | tmul a b =>
    rw [TensorProduct.comm_tmul, tensorPairAction_tmul_eq_map, tensorPairAction_tmul_eq_map,
      TensorProduct.map_comm]

variable {M N} {A' B' : Type*} [Semiring A'] [Algebra R A'] [Semiring B'] [Algebra R B']
  [Module A' M] [IsScalarTower R A' M] [Module B' N] [IsScalarTower R B' N]

/-- If `A` acts on `M` through `f : A → A'` and `B` acts on `N` through `g : B → B'`, then
`t : A ⊗ B` acts on `M ⊗ N` as its image in `A' ⊗ B'`. The maps `f` and `g` need only be
`R`-linear. -/
theorem tensorPairAction_map {f : A →ₗ[R] A'} {g : B →ₗ[R] B'}
    (hM : ∀ (a : A) (m : M), f a • m = a • m) (hN : ∀ (b : B) (n : N), g b • n = b • n)
    (t : A ⊗[R] B) :
    tensorPairAction R M N (TensorProduct.map f g t) = tensorPairAction R M N t := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => rw [map_add, map_add, map_add, ht, hu]
  | tmul a b =>
    have ha : Algebra.lsmul R R M (f a) = Algebra.lsmul R R M a := LinearMap.ext (hM a)
    have hb : Algebra.lsmul R R N (g b) = Algebra.lsmul R R N b := LinearMap.ext (hN b)
    rw [TensorProduct.map_tmul, tensorPairAction_tmul_eq_map, tensorPairAction_tmul_eq_map, ha, hb]

end TauCeti.BialgebraModule
