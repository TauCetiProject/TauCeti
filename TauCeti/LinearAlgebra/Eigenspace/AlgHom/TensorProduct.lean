/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.AlgHom
public import TauCeti.LinearAlgebra.Eigenspace.Transport
public import TauCeti.RingTheory.GradedAlgebra.MulEquiv
public import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Multiplication of eigenspaces of an algebra endomorphism

For an algebra endomorphism `f`, multiplication sends the tensor product of its `a`- and
`b`-eigenspaces to its `a * b`-eigenspace. The map commutes with equivariant algebra maps.
Multiplication is an equivalence
when the first space contains a unit and all fixed elements are scalars.

This gives the degree-one tensor step in the change of uniformizer of Fargues–Fontaine,
*Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406, §6.1.
-/

public noncomputable section

open TensorProduct Module.End TauCeti

namespace AlgHom

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Equivariant algebra maps preserve multiplication of eigenspaces. -/
theorem eigenspaceMulTensorMap_naturality [Ring B] [Algebra R B] (g : A →ₐ[R] B)
    {f : A →ₐ[R] A} {k : B →ₐ[R] B} (h : g.comp f = k.comp g) (a b : R) :
    let hc : k.toLinearMap.comp g.toLinearMap = g.toLinearMap.comp f.toLinearMap := by
      simpa only [comp_toLinearMap] using congrArg AlgHom.toLinearMap h.symm
    (g.toLinearMap.eigenspaceMapOfCommute hc (a * b)).comp
      (gradedMulMap (fun r : Additive R ↦ eigenspace f.toLinearMap r.toMul)
        (.ofMul a) (.ofMul b)) =
      (gradedMulMap (fun r : Additive R ↦ eigenspace k.toLinearMap r.toMul)
        (.ofMul a) (.ofMul b)).comp
        (TensorProduct.map (g.toLinearMap.eigenspaceMapOfCommute hc a)
          (g.toLinearMap.eigenspaceMapOfCommute hc b)) := by
  dsimp only
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, map_tmul, LinearMap.coe_eigenspaceMapOfCommute_apply,
    coe_gradedMulMap_tmul, toLinearMap_apply, map_mul]

private def fixedScalarEquiv (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x) :
    eigenspace f.toLinearMap a ≃ₗ[R] (⊥ : Subalgebra R A).toSubmodule := by
  have fixed : eigenspace f.toLinearMap 1 = (⊥ : Subalgebra R A).toSubmodule := by
    ext x
    rw [mem_eigenspace_iff, toLinearMap_apply, one_smul, Subalgebra.mem_toSubmodule,
      Algebra.mem_bot]
    exact ⟨h x, by rintro ⟨r, rfl⟩; exact f.commutes r⟩
  exact ((mulUnitEigenspaceEquiv f hu 1).trans
    (LinearEquiv.ofEq _ _ (by rw [mul_one]))).symm.trans (LinearEquiv.ofEq _ _ fixed)

private theorem coe_fixedScalarEquiv (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (x : eigenspace f.toLinearMap a) : (fixedScalarEquiv f hu h x : A) = ↑u⁻¹ * x := by
  rw [fixedScalarEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply, coe_mulUnitEigenspaceEquiv_symm_apply]
  rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

/-- Multiplication is an equivalence if the first eigenspace contains a unit
and every fixed element is a scalar. -/
def eigenspaceMulTensorEquiv (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) : eigenspace f.toLinearMap a ⊗[R] eigenspace f.toLinearMap b ≃ₗ[R]
      eigenspace f.toLinearMap (a * b) := by
  exact (TensorProduct.congr (fixedScalarEquiv f hu h) (LinearEquiv.refl R _)).trans
    ((eigenspace f.toLinearMap b).lTensorOne.trans (mulUnitEigenspaceEquiv f hu b))

private theorem scalar_mul (N : Submodule R A) (t : (⊥ : Subalgebra R A)) (y : N) :
    (N.lTensorOne (t ⊗ₜ y) : A) = t * y := by
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp t.property
  have ht : algebraMap R (⊥ : Subalgebra R A) r = t := Subtype.ext hr
  rw [← ht, Submodule.lTensorOne_tmul, Submodule.coe_smul, Algebra.smul_def]
  rfl

/-- The tensor equivalence acts by multiplication on pure tensors. -/
@[simp]
theorem coe_eigenspaceMulTensorEquiv_tmul (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) (x : eigenspace f.toLinearMap a) (y : eigenspace f.toLinearMap b) :
    (eigenspaceMulTensorEquiv f hu h b (x ⊗ₜ y) : A) = x * y := by
  rw [eigenspaceMulTensorEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.trans_apply, coe_mulUnitEigenspaceEquiv_apply]
  rw [LinearEquiv.refl_apply, scalar_mul]
  rw [coe_fixedScalarEquiv]
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- The inverse places the given unit in the first factor and divides the second by it. -/
@[simp]
theorem eigenspaceMulTensorEquiv_symm_apply (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) (z : eigenspace f.toLinearMap (a * b)) :
    (eigenspaceMulTensorEquiv f hu h b).symm z =
      (⟨u, mem_eigenspace_iff.mpr hu⟩ : eigenspace f.toLinearMap a) ⊗ₜ
        (mulUnitEigenspaceEquiv f hu b).symm z := by
  apply (eigenspaceMulTensorEquiv f hu h b).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [coe_eigenspaceMulTensorEquiv_tmul, coe_mulUnitEigenspaceEquiv_symm_apply]
  simp [← mul_assoc]

end AlgHom
