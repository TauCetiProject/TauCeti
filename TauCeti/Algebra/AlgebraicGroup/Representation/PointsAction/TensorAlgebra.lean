/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.TensorAlgebra.BaseChange
import TauCeti.LinearAlgebra.TensorAlgebra.Functoriality

/-!
# Points fixing a tensor, after extension of the base ring

Let `M` be a comodule over a bialgebra `H` over `R`, let `K` be a commutative `R`-algebra, and let
`g` be a point of `H` with values in a commutative `K`-algebra `A`. A tensor `t` over `R` has an
image in `TensorAlgebra K (K ⊗[R] M)`, a representation of the base change `K ⊗[R] H`. This file
shows that `g` fixes `t` exactly when the corresponding point of `K ⊗[R] H` fixes that image.

## Main declarations

* `TauCeti.Comodule.endOfPoint_tensorAlgebra_baseChange_eq_iff`: fixing a tensor is invariant under
  extension of the base ring.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H M K A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M] [CommSemiring K] [Algebra R K]
  [CommSemiring A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

attribute [local instance] Comodule.tensorAlgebra

/-- **Fixing a tensor is invariant under extension of the base ring.** A point `g` of `H` with
values in a `K`-algebra `A` fixes a tensor `t` over `R` exactly when the corresponding point of
`K ⊗[R] H` fixes the image of `t` in `TensorAlgebra K (K ⊗[R] M)`. -/
theorem endOfPoint_tensorAlgebra_baseChange_eq_iff (g : H →ₐ[R] A) (t : TensorAlgebra R M) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) K
    endOfPoint (TensorAlgebra K (K ⊗[R] M)) (AlgHom.liftEquiv R K H A g)
        (1 ⊗ₜ[K] TensorAlgebra.baseChange R M K t) = 1 ⊗ₜ[K] TensorAlgebra.baseChange R M K t ↔
      endOfPoint (TensorAlgebra R M) g (1 ⊗ₜ[R] t) = 1 ⊗ₜ[R] t := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := M) K
  -- `A ⊗ (K ⊗ M) ≃ A ⊗ M` identifies the tensor algebras over `A`, the actions and
  -- the images of `t`
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange R K A A M
  have hinj : Function.Injective (TensorAlgebra.map A c.toLinearMap) :=
    Function.LeftInverse.injective (g := TensorAlgebra.map A c.symm.toLinearMap) fun x ↦ by
      rw [← AlgHom.comp_apply, TensorAlgebra.map_comp_map]
      simp
  have ht : TensorAlgebra.map A c.toLinearMap
      (TensorAlgebra.baseChange K (K ⊗[R] M) A (TensorAlgebra.baseChange R M K t)) =
        TensorAlgebra.baseChange R M A t := by
    have : (((TensorAlgebra.map A c.toLinearMap).restrictScalars R).comp
        ((TensorAlgebra.baseChange K (K ⊗[R] M) A).restrictScalars R)).comp
          (TensorAlgebra.baseChange R M K) = TensorAlgebra.baseChange R M A :=
      TensorAlgebra.hom_ext (LinearMap.ext fun m ↦ by simp [c])
    exact DFunLike.congr_fun this t
  have hact (x : TensorAlgebra A (A ⊗[K] (K ⊗[R] M))) :
      TensorAlgebra.map A c.toLinearMap (TensorAlgebra.lift A (TensorAlgebra.ι A ∘ₗ
          endOfPoint (K ⊗[R] M) (AlgHom.liftEquiv R K H A g)) x) =
        TensorAlgebra.lift A (TensorAlgebra.ι A ∘ₗ endOfPoint M g)
          (TensorAlgebra.map A c.toLinearMap x) := by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    refine DFunLike.congr_fun (TensorAlgebra.hom_ext (LinearMap.ext fun y ↦ ?_)) x
    simp [c, cancelBaseChange_endOfPoint_liftEquiv]
  rw [endOfPoint_tensorAlgebra_one_tmul_eq_iff, endOfPoint_tensorAlgebra_one_tmul_eq_iff,
    ← hinj.eq_iff, hact, ht]

end TauCeti.Comodule
