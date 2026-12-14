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
scalar-extended tensor power. Its underlying tensor-power map applies the coefficient map
`m ↦ 1 ⊗ m` in every slot. This works over any scalar algebra, in particular for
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

/-- On a pure scalar tensor, the underlying tensor-power map extends coefficients in each
slot and multiplies by the scalar. -/
@[simp]
theorem coe_symmetricTensorsBaseChangeEquiv_tmul (n : ℕ) (s : S)
    (t : symmetricTensors R M n) :
    (symmetricTensorsBaseChangeEquiv R M S n (s ⊗ₜ[R] t) : ⨂[S]^n (S ⊗[R] M)) =
      s • PiTensorProduct.lift
        (((PiTensorProduct.tprod S).restrictScalars R).compLinearMap
          fun _ : Fin n ↦ TensorProduct.mk R S M 1) (t : ⨂[R]^n M) := by
  let φ : (⨂[R]^n M) →ₗ[R] ⨂[S]^n (S ⊗[R] M) :=
    PiTensorProduct.lift (((PiTensorProduct.tprod S).restrictScalars R).compLinearMap
      fun _ : Fin n ↦ TensorProduct.mk R S M 1)
  let F := (symmetricTensors S (S ⊗[R] M) n).subtype ∘ₗ
    (symmetricTensorsBaseChangeEquiv R M S n).toLinearMap ∘ₗ
    (symmetricTensorMap R M n).baseChange S
  have h : (LinearMap.liftBaseChangeEquiv S).symm F = φ ∘ₗ toTensorPower n := by
    apply homogeneousSubmodule_ext_prod_dp
    intro p m k hk
    classical
    obtain ⟨l, rfl⟩ := Finsupp.equivFunOnFinite.surjective k
    simp only [Finsupp.equivFunOnFinite_apply] at hk ⊢
    simp only [F, LinearMap.liftBaseChangeEquiv_symm_apply,
      symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
      coe_symmetricTensorMap_apply]
    rw [baseChangeHomogeneousEquiv_one_tmul_prod_dp R M S n m l hk,
      toTensorPower_prod_dp_eq_sum_tprod n _ _ l (Finset.subset_univ _) hk,
      toTensorPower_prod_dp_eq_sum_tprod n _ _ l (Finset.subset_univ _) hk]
    simp only [map_sum, φ, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.coe_restrictScalars, TensorProduct.mk_apply]
  obtain ⟨x, rfl⟩ := (symmetricTensorMap_bijective (R := R) (M := M) n).surjective t
  have he := (LinearMap.liftBaseChangeEquiv S).symm_apply_eq.mp h
  simpa only [F, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
    Submodule.subtype_apply, LinearMap.liftBaseChange_tmul, coe_symmetricTensorMap_apply] using
    LinearMap.congr_fun he (s ⊗ₜ[R] x)

/-- The diagonal tensor of `1 ⊗ m` is the scalar extension of the diagonal tensor of `m`. -/
@[simp]
theorem symmetricTensorsBaseChangeEquiv_tmul_tprod_const (n : ℕ) (s : S) (m : M) :
    symmetricTensorsBaseChangeEquiv R M S n
        (s ⊗ₜ[R] ⟨PiTensorProduct.tprod R fun _ ↦ m, tprod_const_mem_symmetricTensors m⟩) =
      s • ⟨PiTensorProduct.tprod S fun _ ↦ (1 : S) ⊗ₜ[R] m,
        tprod_const_mem_symmetricTensors _⟩ := by
  apply Subtype.ext
  simp only [coe_symmetricTensorsBaseChangeEquiv_tmul, Submodule.coe_smul,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.coe_restrictScalars, TensorProduct.mk_apply]

open DividedPowerAlgebra

/-- The scalar extension of the symmetric-tensor coproduct agrees with the coproduct
on the scalar-extended coefficient module. -/
theorem symmetricTensorsCoproduct_comp_symmetricTensorsBaseChangeEquiv (a b : ℕ) :
    symmetricTensorsCoproduct S (S ⊗[R] M) a b ∘ₗ
        (symmetricTensorsBaseChangeEquiv R M S (a + b)).toLinearMap =
      TensorProduct.map (symmetricTensorsBaseChangeEquiv R M S a).toLinearMap
        (symmetricTensorsBaseChangeEquiv R M S b).toLinearMap ∘ₗ
        (distribBaseChange R S (symmetricTensors R M a) (symmetricTensors R M b)).toLinearMap ∘ₗ
        (symmetricTensorsCoproduct R M a b).baseChange S := by
  apply (LinearMap.cancel_right
    ((symmetricTensorEquiv R M (a + b)).baseChange R S _ _).surjective).mp
  simp only [LinearEquiv.coe_baseChange, toLinearMap_symmetricTensorEquiv]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  -- Compare the input and transport the homogeneous coproduct across scalar extension.
  rw [← LinearMap.comp_apply _ ((symmetricTensorMap R M (a + b)).baseChange S),
    symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap, LinearMap.comp_apply,
    ← LinearMap.comp_apply (symmetricTensorsCoproduct S (S ⊗[R] M) a b),
    symmetricTensorsCoproduct_comp_symmetricTensorMap, LinearMap.comp_apply,
    ← LinearMap.comp_apply (homogeneousCoproduct S (S ⊗[R] M) a b),
    homogeneousCoproduct_comp_baseChangeHomogeneousEquiv]
  -- Distribute scalar extension and compare the two output factors.
  rw [← LinearMap.comp_apply (LinearMap.baseChange S _), ← LinearMap.baseChange_comp,
    symmetricTensorsCoproduct_comp_symmetricTensorMap, LinearMap.baseChange_comp]
  simp only [LinearMap.comp_apply]
  have hdist := LinearMap.congr_fun
    (distribBaseChange_comp_baseChange_map (A := S)
      (symmetricTensorMap R M a) (symmetricTensorMap R M b))
    ((homogeneousCoproduct R M a b).baseChange S x)
  simp only [LinearMap.comp_apply] at hdist
  rw [hdist]
  rw [← LinearMap.comp_apply (TensorProduct.map
      (symmetricTensorsBaseChangeEquiv R M S a).toLinearMap
      (symmetricTensorsBaseChangeEquiv R M S b).toLinearMap),
    ← TensorProduct.map_comp, ← LinearMap.comp_apply (TensorProduct.map
      (symmetricTensorMap S (S ⊗[R] M) a) (symmetricTensorMap S (S ⊗[R] M) b)),
    ← TensorProduct.map_comp, symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap,
    symmetricTensorsBaseChangeEquiv_comp_baseChange_symmetricTensorMap]

end TauCeti.TensorPower
