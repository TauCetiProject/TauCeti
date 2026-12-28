/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.AlgHom
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Multiplication of eigenspaces of an algebra endomorphism

For an algebra endomorphism `f`, multiplication sends the tensor product of its `a`- and
`b`-eigenspaces to its `a * b`-eigenspace. The map commutes with equivariant algebra maps.
If the first space contains a unit and the fixed elements are scalars,
`AlgHom.eigenspaceMulTensorEquiv` identifies this
tensor product with the product eigenspace. The unit is used only in the proof of bijectivity.

This gives the degree-one tensor step in the change of uniformizer of Fargues–Fontaine,
*Courbes et fibrés vectoriels en théorie de Hodge p-adique*, Astérisque 406, §6.1.
-/

public noncomputable section

open TensorProduct Module.End

namespace AlgHom

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Multiplication restricted to a tensor product of two eigenspaces. -/
def eigenspaceMulTensorMap (f : A →ₐ[R] A) (a b : R) :
    eigenspace f.toLinearMap a ⊗[R] eigenspace f.toLinearMap b →ₗ[R]
      eigenspace f.toLinearMap (a * b) :=
  (Submodule.inclusion (Submodule.mul_le.mpr (by
    intro x hx y hy
    rw [mem_eigenspace_iff, toLinearMap_apply, map_mul]
    rw [mem_eigenspace_iff, toLinearMap_apply] at hx hy
    rw [hx, hy, smul_mul_smul_comm]))).comp (Submodule.mulMap' _ _)

/-- On a pure tensor the map takes the product of its two factors. -/
@[simp]
theorem coe_eigenspaceMulTensorMap_tmul (f : A →ₐ[R] A) {a b : R}
    (x : eigenspace f.toLinearMap a) (y : eigenspace f.toLinearMap b) :
    (f.eigenspaceMulTensorMap a b (x ⊗ₜ[R] y) : A) = x * y := by
  exact Submodule.val_mulMap'_tmul x y

/-- Equivariant algebra maps preserve multiplication of eigenspaces. -/
theorem eigenspaceMulTensorMap_naturality [Ring B] [Algebra R B] (g : A →ₐ[R] B)
    {f : A →ₐ[R] A} {k : B →ₐ[R] B} (h : g.comp f = k.comp g) (a b : R) :
    let hc : k.toLinearMap.comp g.toLinearMap = g.toLinearMap.comp f.toLinearMap := by
      simpa only [comp_toLinearMap] using congrArg AlgHom.toLinearMap h.symm
    (g.toLinearMap.eigenspaceMapOfCommute hc (a * b)).comp (f.eigenspaceMulTensorMap a b) =
      (k.eigenspaceMulTensorMap a b).comp
        (TensorProduct.map (g.toLinearMap.eigenspaceMapOfCommute hc a)
          (g.toLinearMap.eigenspaceMapOfCommute hc b)) := by
  dsimp only
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, map_tmul, LinearMap.coe_eigenspaceMapOfCommute_apply,
    coe_eigenspaceMulTensorMap_tmul, toLinearMap_apply, map_mul]

/-- If the first eigenspace contains a unit and all fixed elements are scalars,
multiplication is bijective. -/
theorem eigenspaceMulTensorMap_bijective_of_unit (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) : Function.Bijective (f.eigenspaceMulTensorMap a b) := by
  let v : eigenspace f.toLinearMap a := ⟨u, mem_eigenspace_iff.mpr hu⟩
  let e := f.mulUnitEigenspaceEquiv hu b
  let inv := (TensorProduct.mk R _ _ v).comp e.symm.toLinearMap
  have hr : Function.RightInverse inv (f.eigenspaceMulTensorMap a b) := by
    intro y
    apply Subtype.ext
    simp [inv, v, e]
  have hl : inv.comp (f.eigenspaceMulTensorMap a b) = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    obtain ⟨r, hr⟩ := f.exists_smul_unit_of_mem_eigenspace hu h x
    have hx : x = r • v := hr.symm
    have he : f.eigenspaceMulTensorMap a b (v ⊗ₜ[R] y) = e y := by
      apply Subtype.ext
      simp [v, e]
    have ht : (r • v) ⊗ₜ[R] y = r • (v ⊗ₜ[R] y) := (smul_tmul' r v y).symm
    rw [hx, ht, map_smul, LinearMap.comp_apply, he]
    simp [inv]
  exact ⟨Function.LeftInverse.injective (g := inv) (fun x ↦ LinearMap.congr_fun hl x),
    hr.surjective⟩

/-- Canonical multiplication equivalence when the fixed elements are scalars and the first
eigenspace contains a unit. -/
def eigenspaceMulTensorEquiv (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) : eigenspace f.toLinearMap a ⊗[R] eigenspace f.toLinearMap b ≃ₗ[R]
      eigenspace f.toLinearMap (a * b) :=
  LinearEquiv.ofBijective _ (f.eigenspaceMulTensorMap_bijective_of_unit hu h b)

/-- The linear map underlying the equivalence is multiplication. -/
@[simp]
theorem eigenspaceMulTensorEquiv_toLinearMap (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) : (f.eigenspaceMulTensorEquiv hu h b).toLinearMap = f.eigenspaceMulTensorMap a b := by
  apply LinearMap.ext
  intro z
  exact LinearEquiv.ofBijective_apply (f := f.eigenspaceMulTensorMap a b)
    (hf := f.eigenspaceMulTensorMap_bijective_of_unit hu h b) z

/-- The equivalence multiplies the factors of a pure tensor. -/
@[simp]
theorem coe_eigenspaceMulTensorEquiv_tmul (f : A →ₐ[R] A) {a b : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (x : eigenspace f.toLinearMap a) (y : eigenspace f.toLinearMap b) :
    (f.eigenspaceMulTensorEquiv hu h b (x ⊗ₜ[R] y) : A) = x * y := by
  exact coe_eigenspaceMulTensorMap_tmul f x y

/-- The inverse can be computed by placing the unit in the first factor and dividing by it
in the second. -/
@[simp]
theorem eigenspaceMulTensorEquiv_symm_apply (f : A →ₐ[R] A) {a b : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (y : eigenspace f.toLinearMap (a * b)) :
    (f.eigenspaceMulTensorEquiv hu h b).symm y =
      (⟨u, mem_eigenspace_iff.mpr hu⟩ : eigenspace f.toLinearMap a) ⊗ₜ[R]
        (f.mulUnitEigenspaceEquiv hu b).symm y := by
  apply (f.eigenspaceMulTensorEquiv hu h b).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  apply Subtype.ext
  rw [coe_eigenspaceMulTensorEquiv_tmul, Subtype.coe_mk]
  simpa only [coe_mulUnitEigenspaceEquiv_apply] using
    congrArg Subtype.val ((f.mulUnitEigenspaceEquiv hu b).apply_symm_apply y)

end AlgHom
