/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import TauCeti.RingTheory.DividedPowerAlgebra.Coproduct
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of symmetric tensors

For projective modules, Roby's comparison `DividedPowerAlgebra.symmetricTensorEquiv`
transports `DividedPowerAlgebra.baseChangeHomogeneousEquiv` to an equivalence between
the scalar extension of the permutation invariants and the permutation invariants of the
scalar-extended tensor power. On diagonal tensors the equivalence applies the coefficient
map `m ↦ 1 ⊗ m` in every slot. This works over any scalar algebra, in particular for
restrictions of finite locally free modules to principal opens of an affine base.

The comparison commutes with the bidegree coproduct on symmetric tensors.
-/

public noncomputable section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

namespace TauCeti.TensorPower

open _root_.DividedPowerAlgebra _root_.TensorPower

variable (R M S : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommSemiring S] [Algebra R S]

variable [Module.Projective R M]

/-- Symmetric tensors of a projective module commute with extension of scalars. -/
def symmetricTensorsBaseChangeEquiv (n : ℕ) :
    S ⊗[R] symmetricTensors R M n ≃ₗ[S] symmetricTensors S (S ⊗[R] M) n :=
  ((symmetricTensorEquiv R M n).baseChange R S _ _).symm ≪≫ₗ
    baseChangeHomogeneousEquiv R M S n ≪≫ₗ symmetricTensorEquiv S (S ⊗[R] M) n

/-- The scalar extension of Roby's comparison agrees with Roby's comparison after scalar
extension of homogeneous divided powers. -/
theorem symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap (n : ℕ) :
    (symmetricTensorsBaseChangeEquiv R M S n).toLinearMap ∘ₗ
        (symmetricTensorMap R M n).baseChange S =
      symmetricTensorMap S (S ⊗[R] M) n ∘ₗ (baseChangeHomogeneousEquiv R M S n).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [symmetricTensorsBaseChangeEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, ← toLinearMap_symmetricTensorEquiv, ← LinearEquiv.coe_baseChange,
    LinearEquiv.symm_apply_apply]

/-- On a pure scalar tensor, the comparison extends coefficients in the homogeneous
divided-power algebra and multiplies by the scalar. -/
@[simp]
theorem symmetricTensorsBaseChangeEquiv_tmul_symmetricTensorMap (n : ℕ) (s : S)
    (x : homogeneousSubmodule (R := R) (M := M) n) :
    symmetricTensorsBaseChangeEquiv R M S n (s ⊗ₜ[R] symmetricTensorMap R M n x) =
      s • symmetricTensorMap S (S ⊗[R] M) n ⟨map S (TensorProduct.mk R S M 1) x,
        map_mem_homogeneousSubmodule (TensorProduct.mk R S M 1) x.property⟩ := by
  have h := LinearMap.congr_fun
    (symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap R M S n) (s ⊗ₜ[R] x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul] at h
  rw [h, ← map_smul]
  congr 1
  apply Subtype.ext
  rw [coe_baseChangeHomogeneousEquiv_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply,
    baseChangeEquiv_tmul, Submodule.coe_smul]

/-- The diagonal tensor of `1 ⊗ m` is the scalar extension of the diagonal tensor of `m`. -/
@[simp]
theorem symmetricTensorsBaseChangeEquiv_tmul_tprod_const (n : ℕ) (s : S) (m : M) :
    symmetricTensorsBaseChangeEquiv R M S n
        (s ⊗ₜ[R] ⟨PiTensorProduct.tprod R fun _ ↦ m, tprod_const_mem_symmetricTensors m⟩) =
      s • ⟨PiTensorProduct.tprod S fun _ ↦ (1 : S) ⊗ₜ[R] m,
        tprod_const_mem_symmetricTensors _⟩ := by
  rw [← symmetricTensorMap_dp, symmetricTensorsBaseChangeEquiv_tmul_symmetricTensorMap]
  congr 1
  rw [← symmetricTensorMap_dp]
  congr 1
  apply Subtype.ext
  simp

open DividedPowerAlgebra

local notation "Γ" => homogeneousSubmodule (R := R) (M := M)

/-- The scalar extension of the symmetric-tensor coproduct agrees with the coproduct
on the scalar-extended coefficient module. -/
theorem symmetricTensorsCoproduct_comp_symmetricTensorsBaseChangeEquiv (a b : ℕ) :
    symmetricTensorsCoproduct S (S ⊗[R] M) a b ∘ₗ
        (symmetricTensorsBaseChangeEquiv R M S (a + b)).toLinearMap =
      TensorProduct.map (symmetricTensorsBaseChangeEquiv R M S a).toLinearMap
        (symmetricTensorsBaseChangeEquiv R M S b).toLinearMap ∘ₗ
        (distribBaseChange R S (symmetricTensors R M a) (symmetricTensors R M b)).toLinearMap ∘ₗ
        (symmetricTensorsCoproduct R M a b).baseChange S := by
  apply LinearMap.ext
  intro t
  obtain ⟨z, rfl⟩ := ((symmetricTensorEquiv R M (a + b)).baseChange R S _ _).surjective t
  let f := symmetricTensorMap R M a
  let g := symmetricTensorMap R M b
  let e := distribBaseChange R S (Γ a) (Γ b)
  let e' := distribBaseChange R S (symmetricTensors R M a) (symmetricTensors R M b)
  have hdist (u : S ⊗[R] (Γ a ⊗[R] Γ b)) :
      e' ((TensorProduct.map f g).baseChange S u) =
        TensorProduct.map (f.baseChange S) (g.baseChange S) (e u) := by
    apply e'.symm.injective
    have h := LinearMap.congr_fun
      (TensorProduct.AlgebraTensorModule.distribBaseChange_symm_comp_map_baseChange
        (A := S) f g) (e u)
    simpa only [e, e', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] using h.symm
  have hΔ : symmetricTensorsCoproduct R M a b ∘ₗ symmetricTensorMap R M (a + b) =
      TensorProduct.map f g ∘ₗ homogeneousCoproduct R M a b :=
    LinearMap.ext (symmetricTensorsCoproduct_symmetricTensorMap a b)
  have hbase := LinearMap.congr_fun
    (homogeneousCoproduct_comp_baseChangeHomogeneousEquiv (R := R) (M := M) S a b) z
  simp only [LinearMap.comp_apply] at hbase
  have hz := LinearMap.congr_fun
    (LinearEquiv.coe_baseChange R S _ _ (symmetricTensorEquiv R M (a + b))) z
  rw [toLinearMap_symmetricTensorEquiv] at hz
  simp only [LinearEquiv.coe_toLinearMap] at hz
  simp only [LinearMap.comp_apply, hz]
  rw [← LinearMap.comp_apply (symmetricTensorsBaseChangeEquiv R M S (a + b)).toLinearMap,
    symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap, LinearMap.comp_apply,
    symmetricTensorsCoproduct_symmetricTensorMap, hbase]
  rw [← LinearMap.comp_apply ((symmetricTensorsCoproduct R M a b).baseChange S),
    ← LinearMap.baseChange_comp, hΔ, LinearMap.baseChange_comp, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_toLinearMap]
  rw [hdist, TensorProduct.map_map, TensorProduct.map_map]
  dsimp only [f, g, e]
  rw [symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap,
    symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap]

end TauCeti.TensorPower
