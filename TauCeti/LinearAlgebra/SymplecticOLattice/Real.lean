/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.StarOrder
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Real symplectic spaces of integral symplectic lattices

Extending the ambient rational pairing to the reals gives a symplectic form. The real vector
space is canonically the real scalar extension of the underlying integer lattice.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V)

/-- The real scalar extension of the rational symplectic pairing. -/
def realForm : SymplecticForm (ℝ ⊗[ℚ] V) where
  toBilinForm := L.pairing.baseChange ℝ
  isAlt := L.isAlt.baseChange
  nondegenerate := L.nondegenerate.baseChange ℝ

@[simp]
theorem realForm_toBilinForm : L.realForm.toBilinForm = L.pairing.baseChange ℝ := (rfl)

/-- The embedding of the lattice by unit pure tensors exhibits the realified rational space
as base change from the integers to the reals. -/
theorem isBaseChange_realification : IsBaseChange ℝ
    ((TensorProduct.mk ℚ ℝ V 1).restrictScalars ℤ ∘ₗ L.lattice.subtype) :=
  (Submodule.isBaseChange_subtype (K := ℚ) L.lattice).comp (TensorProduct.isBaseChange ℚ V ℝ)

/-- The canonical identification of the realification of the integer lattice with the
realification of the rational vector space containing it. -/
def realificationEquiv : (ℝ ⊗[ℤ] L.lattice) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V) :=
  L.isBaseChange_realification.equiv

@[simp]
theorem realificationEquiv_tmul (a : ℝ) (x : L.lattice) :
    L.realificationEquiv (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℚ] (x : V) := by
  rw [realificationEquiv, IsBaseChange.equiv_tmul]
  simp [TensorProduct.smul_tmul']

/-- The realification equivalence preserves the pairing, including its integral normalization. -/
theorem realForm_realificationEquiv (x y : ℝ ⊗[ℤ] L.lattice) :
    L.realForm (L.realificationEquiv x) (L.realificationEquiv y) = L.baseChange ℝ x y := by
  have he : L.baseChange ℝ = L.integralPairing.baseChange ℝ := by
    refine TensorProduct.AlgebraTensorModule.ext fun a z => ?_
    refine TensorProduct.AlgebraTensorModule.ext fun b w => ?_
    rw [L.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
  rw [he]
  refine L.isBaseChange_realification.bilinForm_baseChange L.integralPairing
    L.realForm.toBilinForm (fun z w => ?_) x y
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
    Submodule.subtype_apply, realForm_toBilinForm, LinearMap.BilinForm.baseChange_tmul, one_mul]
  rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply ℤ ℚ ℝ]
  exact congrArg (algebraMap ℚ ℝ) (L.integralPairing_spec z w).symm

/-- The order action on the realified rational space is adjoint to the action of the involution. -/
theorem realForm_adjoint (a : O) (x y : ℝ ⊗[ℚ] V) :
    L.realForm (baseChangeToModuleEnd ℚ ℝ O V a x) y =
      L.realForm x (baseChangeToModuleEnd ℚ ℝ O V (star a) y) := by
  simp only [baseChangeToModuleEnd_apply]
  exact LinearMap.IsAdjointPair.baseChange (A := ℝ)
    (f := DistribSMul.toLinearMap ℚ V a) (g := DistribSMul.toLinearMap ℚ V (star a))
    (L.adjoint a) x y

/-- The canonical realification equivalence also intertwines the order action. -/
theorem realificationEquiv_action (a : O) (x : ℝ ⊗[ℤ] L.lattice) :
    L.realificationEquiv (baseChangeToModuleEnd ℤ ℝ O L.lattice a x) =
      baseChangeToModuleEnd ℚ ℝ O V a (L.realificationEquiv x) := by
  have he : L.realificationEquiv.toLinearMap ∘ₗ baseChangeToModuleEnd ℤ ℝ O L.lattice a =
      baseChangeToModuleEnd ℚ ℝ O V a ∘ₗ L.realificationEquiv.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun r z => ?_
    simp
  exact LinearMap.congr_fun he x

section StarOrder

variable {B W : Type*} [Ring B] [StarRing B] [Algebra ℚ B] [AddCommGroup W]
  [Module ℚ W] [Module B W] {O₁ O₂ : StarOrder B}

/-- The extended algebra action is adjoint to the action of the involution, including for
coefficients outside the integral order. -/
theorem realForm_adjoint_algebra (L : SymplecticOLattice O₁ W)
    (b : B) (x y : ℝ ⊗[ℚ] W) :
    L.realForm (baseChangeToModuleEnd ℚ ℝ B W b x) y =
      L.realForm x (baseChangeToModuleEnd ℚ ℝ B W (star b) y) := by
  simp only [baseChangeToModuleEnd_apply]
  exact LinearMap.IsAdjointPair.baseChange (A := ℝ)
    (f := DistribSMul.toLinearMap ℚ W b) (g := DistribSMul.toLinearMap ℚ W (star b))
    (L.adjoint_algebra b) x y

/-- The real symplectic form is unchanged by restriction of the order. -/
@[simp]
theorem realForm_ofSubOrder (L : SymplecticOLattice O₁ W) (h : O₂ ≤ O₁) :
    (L.ofSubOrder h).realForm = L.realForm :=
  SymplecticForm.toBilinForm_injective (by simp)

end StarOrder

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The scalar-order adapter preserves the real symplectic form. -/
@[simp]
theorem realForm_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.realForm = L.realForm :=
  SymplecticForm.toBilinForm_injective (by simp)

end TauCeti.SymplecticOLattice
