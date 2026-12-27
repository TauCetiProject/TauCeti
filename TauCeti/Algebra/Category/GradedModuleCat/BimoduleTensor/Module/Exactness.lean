/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Category.GradedModuleCat.BimoduleTensor.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact
import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual.Transpose

/-!
# Exactness of a projective graded bimodule tensor action

A graded `(A,B)`-bimodule projective as a right `B`-module acts on graded left
`B`-modules by an exact functor to graded left `A`-modules: the balanced tensor
product with a projective right module is exact on underlying modules, and the
graded exactness criterion then gives preservation of homology. No finiteness is
needed for this.

If the bimodule is moreover finite as a right `B`-module, the underlying balanced
tensor carrier is naturally the ground-ring linear Hom module out of its opposite
dual. Only finiteness over the balancing algebra on the right is needed. Neither
algebra nor the bimodule is required to be finite over the commutative ground
ring. The carrier equivalence is not asserted to preserve the internal grading
or the outer left action. The two module carrier universes are independent.
-/

public section
noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite
open scoped TensorProduct

universe vM vN uk uA uB

variable {k : Type uk} {A : Type uA} {B : Type uB}
  [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (Γ : InternalGrading k A ℤ) (Δ : InternalGrading k B ℤ)

attribute [local instance] instModuleMulOppositeCarrierTensorProduct
  instIsScalarTowerMulOppositeCarrierTensorProduct

variable [GradedAlgebra Γ.piece] [GradedAlgebra Δ.piece]

/-- The underlying tensor carrier is Hom from the opposite dual of a finite projective
right module. This equivalence is linear over the ground ring. -/
def bimoduleModuleTensorHomEquiv
    (M : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    (N : GradedModuleCat.{vN} Δ.piece) :
    GradedModuleCat.bimoduleModuleTensorObj Γ Δ M N ≃ₗ[k]
      ((M →ₗ[Bᵐᵒᵖ] B) →ₗ[B] N) :=
  (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).trans
    (BalancedTensorProduct.rightDualHomEquivBase k B M N)

/-- The tensor–Hom equivalence evaluates a pure tensor by applying the functional. -/
@[simp]
theorem bimoduleModuleTensorHomEquiv_tmul
    (M : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    (N : GradedModuleCat.{vN} Δ.piece) (m : M) (n : N) (p : M →ₗ[Bᵐᵒᵖ] B) :
    bimoduleModuleTensorHomEquiv Γ Δ M N
        (GradedModuleCat.bimoduleModuleTensorTmul Γ Δ M N m n) p =
      p m • n := by
  rw [bimoduleModuleTensorHomEquiv, LinearEquiv.trans_apply,
    bimoduleModuleTensorUnderlyingEquiv_tmul, BalancedTensorProduct.rightDualHomEquivBase_tmul]

/-- The tensor–Hom equivalence is natural in the graded left-module argument. -/
theorem bimoduleModuleTensorHomEquiv_naturality
    (M : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    {N N' : GradedModuleCat.{vN} Δ.piece} (f : N ⟶ N') :
    (f.hom.compRight k).comp (bimoduleModuleTensorHomEquiv Γ Δ M N).toLinearMap =
      (bimoduleModuleTensorHomEquiv Γ Δ M N').toLinearMap.comp
        ((((GradedModuleCat.bimoduleModuleTensor Γ Δ).obj M).map f).hom.restrictScalars k) := by
  apply (LinearMap.cancel_right
    (g := (GradedModuleCat.bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).symm.toLinearMap)
    (GradedModuleCat.bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).symm.surjective).mp
  apply BalancedTensorProduct.hom_ext
  intro m n
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    GradedModuleCat.bimoduleModuleTensorUnderlyingEquiv_symm_tmul]
  -- The curried functor uses bimoduleModuleTensorMap with the identity in the bimodule
  -- variable. Expose that map and the linear-map coercions for its pure-tensor equation.
  change f.hom (bimoduleModuleTensorHomEquiv Γ Δ M N
    (GradedModuleCat.bimoduleModuleTensorTmul Γ Δ M N m n) p) =
    bimoduleModuleTensorHomEquiv Γ Δ M N'
      ((GradedModuleCat.bimoduleModuleTensorMap Γ Δ (𝟙 M) f).hom
        (GradedModuleCat.bimoduleModuleTensorTmul Γ Δ M N m n)) p
  rw [GradedModuleCat.bimoduleModuleTensorMap_tmul, GradedModuleCat.hom_id,
    LinearMap.id_apply, bimoduleModuleTensorHomEquiv_tmul, bimoduleModuleTensorHomEquiv_tmul]
  exact f.hom.map_smul _ _

/-- A graded bimodule projective over the balancing algebra on the right, not necessarily finite,
acts by a functor preserving homology of graded left modules. -/
theorem bimoduleModuleTensor_preservesHomology
    (M : GradedModuleCat.{vM} (Γ.tensorProduct Δ.opposite).piece)
    [Module.Projective Bᵐᵒᵖ M] :
    ((GradedModuleCat.bimoduleModuleTensor.{vM, vN} Γ Δ).obj M).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
    ((GradedModuleCat.bimoduleModuleTensor.{vM, vN} Γ Δ).obj M)
  intro S hS
  apply GradedModuleCat.exact_iff.mpr
  have H := GradedModuleCat.exact_iff.mp hS
  -- The induced maps are the balanced tensor maps, through the identification of the carriers.
  have hnat {N N' : GradedModuleCat.{vN} Δ.piece} (f : N ⟶ N') :
      (BalancedTensorProduct.lTensor k M f.hom).comp
          (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).toLinearMap =
        (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N').toLinearMap.comp
          ((((bimoduleModuleTensor Γ Δ).obj M).map f).hom.restrictScalars k) := by
    apply (LinearMap.cancel_right
      (g := (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).symm.toLinearMap)
      (bimoduleModuleTensorUnderlyingEquiv Γ Δ M N).symm.surjective).mp
    refine BalancedTensorProduct.hom_ext fun m n ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      bimoduleModuleTensorUnderlyingEquiv_symm_tmul, bimoduleModuleTensorUnderlyingEquiv_tmul,
      BalancedTensorProduct.lTensor_tmul]
    -- The curried functor uses `bimoduleModuleTensorMap` with the identity of the bimodule.
    change _ = bimoduleModuleTensorUnderlyingEquiv Γ Δ M N'
      ((bimoduleModuleTensorMap Γ Δ (𝟙 M) f).hom (bimoduleModuleTensorTmul Γ Δ M N m n))
    rw [bimoduleModuleTensorMap_tmul, hom_id, LinearMap.id_apply,
      bimoduleModuleTensorUnderlyingEquiv_tmul]
  exact (Function.Exact.iff_of_ladder_linearEquiv (hnat S.f) (hnat S.g)).mp
    (BalancedTensorProduct.lTensor_exact_of_projective H)

end TauCeti.GradedModuleCat
