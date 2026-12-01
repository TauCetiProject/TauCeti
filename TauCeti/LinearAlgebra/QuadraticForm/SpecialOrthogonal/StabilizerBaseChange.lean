/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Stabilizer

/-!
# Base change for stabilizer embeddings in special orthogonal groups

This file records compatibility of the stabilizer embedding
`QuadraticMap.Isometry.stabilizerHom : SO(Q_W) →* SO(Q_V)` with scalar extension
`TauCeti.QuadraticMap.specialOrthogonalGroupBaseChange`.

## Main results

* `QuadraticMap.Isometry.specialOrthogonalGroupBaseChange_stabilizerHom`: scalar extension
  commutes with `QuadraticMap.Isometry.stabilizerHom`.
-/

public section

open TauCeti TauCeti.QuadraticMap

open scoped TensorProduct

section Stabilizer

/-- Scalar extension commutes with the stabilizer embedding `Isometry.stabilizerHom` of an
isometric embedding `f : Q_W →qᵢ Q_V`. -/
theorem QuadraticMap.Isometry.specialOrthogonalGroupBaseChange_stabilizerHom
    {K W V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V}
    (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (L : Type*) [Field L] [Algebra K L]
    (g : specialOrthogonalGroup Q_W) :
    letI : Invertible (2 : L) := invertibleTwoAlgebraMap K L
    specialOrthogonalGroupBaseChange (A := L) Q_V (f.stabilizerHom hW g) =
      (f.baseChange L).stabilizerHom (QuadraticForm.Nondegenerate.baseChange hW)
        (specialOrthogonalGroupBaseChange (A := L) Q_W g) := by
  let : Invertible (2 : L) := invertibleTwoAlgebraMap K L
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro a v
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
  congr 1
  refine DFunLike.congr_fun (f.linearMap_ext_of_eqOn_range_of_eqOn_orthogonal hW
    (φ := ((specialOrthogonalGroupBaseChange (A := L) Q_V
        (f.stabilizerHom hW g) : (L ⊗[K] V) ≃ₗ[L] (L ⊗[K] V)).toLinearMap.restrictScalars K).comp
      (TensorProduct.mk K L V 1))
    (ψ := (((f.baseChange L).stabilizerHom (QuadraticForm.Nondegenerate.baseChange hW)
        (specialOrthogonalGroupBaseChange (A := L) Q_W g) :
          (L ⊗[K] V) ≃ₗ[L] (L ⊗[K] V)).toLinearMap.restrictScalars K).comp
      (TensorProduct.mk K L V 1))
    ?_ ?_) v
  · intro w
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.mk_apply, specialOrthogonalGroupBaseChange_apply_tmul,
      f.stabilizerHom_apply_apply]
    rw [← f.baseChange_tmul 1 w,
      (f.baseChange L).stabilizerHom_apply_apply (QuadraticForm.Nondegenerate.baseChange hW),
      specialOrthogonalGroupBaseChange_apply_tmul, QuadraticMap.Isometry.baseChange_tmul]
  · intro u hu
    have huL : (1 : L) ⊗ₜ[K] u ∈
        LinearMap.BilinForm.orthogonal (Q_V.baseChange L).polarBilin
          (LinearMap.range (f.baseChange L).toLinearMap) := by
      rw [← f.baseChange_orthogonal_range L]
      exact Submodule.tmul_mem_baseChange_of_mem 1 hu
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.mk_apply, specialOrthogonalGroupBaseChange_apply_tmul,
      f.stabilizerHom_apply_of_mem_orthogonal hW g hu]
    exact ((f.baseChange L).stabilizerHom_apply_of_mem_orthogonal
      (QuadraticForm.Nondegenerate.baseChange hW) _ huL).symm

end Stabilizer
