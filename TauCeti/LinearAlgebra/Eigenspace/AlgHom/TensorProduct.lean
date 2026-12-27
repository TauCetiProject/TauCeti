/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.AlgHom
public import Mathlib.Algebra.Algebra.Bilinear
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
  ((LinearMap.mul' R A).comp (TensorProduct.map
    (eigenspace f.toLinearMap a).subtype (eigenspace f.toLinearMap b).subtype)).codRestrict _ (by
      intro z
      refine TensorProduct.inductionOn z ?_ ?_
      · intro x y
        rw [LinearMap.comp_apply, map_tmul, Submodule.subtype_apply, Submodule.subtype_apply,
          LinearMap.mul'_apply, mem_eigenspace_iff, toLinearMap_apply, map_mul]
        have hx := mem_eigenspace_iff.mp x.property
        have hy := mem_eigenspace_iff.mp y.property
        rw [toLinearMap_apply] at hx hy
        rw [hx, hy, smul_mul_smul_comm]
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy)

/-- On a pure tensor the map takes the product of its two factors. -/
@[simp]
theorem coe_eigenspaceMulTensorMap_tmul (f : A →ₐ[R] A) {a b : R}
    (x : eigenspace f.toLinearMap a) (y : eigenspace f.toLinearMap b) :
    (f.eigenspaceMulTensorMap a b (x ⊗ₜ[R] y) : A) = x * y := by
  rw [eigenspaceMulTensorMap, LinearMap.codRestrict_apply, LinearMap.comp_apply, map_tmul,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mul'_apply]

/-- The restriction of an equivariant algebra map to the eigenspace at `a`. -/
def eigenspaceMapOfCommute [Ring B] [Algebra R B] (g : A →ₐ[R] B)
    {f : A →ₐ[R] A} {k : B →ₐ[R] B} (h : g.comp f = k.comp g) (a : R) :
    eigenspace f.toLinearMap a →ₗ[R] eigenspace k.toLinearMap a :=
  g.toLinearMap.restrict (by
    intro x hx
    rw [mem_eigenspace_iff, toLinearMap_apply] at hx
    rw [mem_eigenspace_iff]
    rw [toLinearMap_apply, toLinearMap_apply, ← comp_apply, ← h, comp_apply, hx, map_smul])

/-- The restriction acts by the original algebra map. -/
@[simp]
theorem coe_eigenspaceMapOfCommute_apply [Ring B] [Algebra R B] (g : A →ₐ[R] B)
    {f : A →ₐ[R] A} {k : B →ₐ[R] B} (h : g.comp f = k.comp g) {a : R}
    (x : eigenspace f.toLinearMap a) : (g.eigenspaceMapOfCommute h a x : B) = g x := by
  rw [eigenspaceMapOfCommute, LinearMap.restrict_apply, Subtype.coe_mk, toLinearMap_apply]

/-- Equivariant algebra maps preserve multiplication of eigenspaces. -/
theorem eigenspaceMulTensorMap_naturality [Ring B] [Algebra R B] (g : A →ₐ[R] B)
    {f : A →ₐ[R] A} {k : B →ₐ[R] B} (h : g.comp f = k.comp g) (a b : R) :
    (g.eigenspaceMapOfCommute h (a * b)).comp (f.eigenspaceMulTensorMap a b) =
      (k.eigenspaceMulTensorMap a b).comp
        (TensorProduct.map (g.eigenspaceMapOfCommute h a) (g.eigenspaceMapOfCommute h b)) := by
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, map_tmul, coe_eigenspaceMapOfCommute_apply,
    coe_eigenspaceMulTensorMap_tmul, map_mul]

/-- If the first eigenspace contains a unit and all fixed elements are scalars,
multiplication is bijective. -/
theorem eigenspaceMulTensorMap_bijective_of_unit [FaithfulSMul R A] (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) : Function.Bijective (f.eigenspaceMulTensorMap a b) := by
  let v : eigenspace f.toLinearMap a := ⟨u, mem_eigenspace_iff.mpr hu⟩
  let l : R →ₗ[R] eigenspace f.toLinearMap a := LinearMap.id.smulRight v
  have hl : Function.Bijective l := by
    constructor
    · intro r s hrs
      have he := congrArg Subtype.val hrs
      simp only [l, LinearMap.smulRight_apply, LinearMap.id_apply, Submodule.coe_smul, v,
        Algebra.smul_def] at he
      exact FaithfulSMul.algebraMap_injective R A (u.isUnit.mul_left_inj.mp he)
    · intro x
      let w := (f.mulUnitEigenspaceEquiv hu 1).symm
      let x' : eigenspace f.toLinearMap (a * 1) := (LinearEquiv.ofEq _ _ (by rw [mul_one])) x
      have hw := mem_eigenspace_iff.mp (w x').property
      rw [toLinearMap_apply, one_smul] at hw
      obtain ⟨r, hr⟩ := h _ hw
      refine ⟨r, Subtype.ext ?_⟩
      rw [LinearMap.smulRight_apply, LinearMap.id_apply, Submodule.coe_smul, Algebra.smul_def,
        Algebra.commutes, hr]
      have hv : (v : A) = u := Subtype.coe_mk _ _
      rw [hv, ← coe_mulUnitEigenspaceEquiv_apply f hu 1 (w x')]
      dsimp only [w]
      rw [LinearEquiv.apply_symm_apply]
      exact LinearEquiv.coe_ofEq_apply _ x
  let e := LinearEquiv.ofBijective l hl
  let t := TensorProduct.congr e (LinearEquiv.refl R (eigenspace f.toLinearMap b))
  have he : (f.eigenspaceMulTensorMap a b).comp t.toLinearMap =
      (f.mulUnitEigenspaceEquiv hu b).toLinearMap.comp (TensorProduct.lid R _).toLinearMap := by
    apply TensorProduct.ext'
    intro r x
    apply Subtype.ext
    dsimp only [t]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, congr_tmul, LinearEquiv.refl_apply,
      coe_eigenspaceMulTensorMap_tmul]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, lid_tmul,
      coe_mulUnitEigenspaceEquiv_apply, Submodule.coe_smul, mul_smul_comm]
    dsimp only [e, l, v]
    rw [LinearEquiv.ofBijective_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      Submodule.coe_smul, Subtype.coe_mk, smul_mul_assoc]
  have ht : Function.Bijective t.toLinearMap := by
    rw [LinearEquiv.coe_toLinearMap]
    exact t.bijective
  apply (Function.Bijective.of_comp_iff _ ht).mp
  rw [← LinearMap.coe_comp, he, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]
  exact (f.mulUnitEigenspaceEquiv hu b).bijective.comp (TensorProduct.lid R _).bijective

/-- Canonical multiplication equivalence when the fixed elements are scalars and the first
eigenspace contains a unit. -/
def eigenspaceMulTensorEquiv [FaithfulSMul R A] (f : A →ₐ[R] A) {a : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (b : R) : eigenspace f.toLinearMap a ⊗[R] eigenspace f.toLinearMap b ≃ₗ[R]
      eigenspace f.toLinearMap (a * b) :=
  LinearEquiv.ofBijective _ (f.eigenspaceMulTensorMap_bijective_of_unit hu h b)

/-- The equivalence multiplies the factors of a pure tensor. -/
@[simp]
theorem coe_eigenspaceMulTensorEquiv_tmul [FaithfulSMul R A] (f : A →ₐ[R] A) {a b : R} {u : Aˣ}
    (hu : f u = a • (u : A)) (h : ∀ x : A, f x = x → ∃ r : R, algebraMap R A r = x)
    (x : eigenspace f.toLinearMap a) (y : eigenspace f.toLinearMap b) :
    (f.eigenspaceMulTensorEquiv hu h b (x ⊗ₜ[R] y) : A) = x * y := by
  rw [eigenspaceMulTensorEquiv, LinearEquiv.ofBijective_apply, coe_eigenspaceMulTensorMap_tmul]

/-- The inverse can be computed by placing the unit in the first factor and dividing by it
in the second. -/
@[simp]
theorem eigenspaceMulTensorEquiv_symm_apply [FaithfulSMul R A] (f : A →ₐ[R] A) {a b : R} {u : Aˣ}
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
