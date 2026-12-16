/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant

/-!
# Scalar extension and endomorphisms of determinant lines

The exterior-algebra comparison restricts to the determinant lines of finite projective
modules, even for nonflat scalar extensions. In particular one can test the action on the
line after localization. The scalar on the line agrees with `LinearMap.projectiveDet`,
which is defined using a free complement, even when the rank varies.

The construction uses `ExteriorAlgebra.baseChangeEquiv` and the rank decomposition of
`TauCeti.projectiveDeterminant`. See also the Stacks Project, Tag 0FJ9.
-/

public section

open scoped Pointwise TensorProduct
open Module

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A]

/-- In the exterior algebra the determinant submodule commutes with arbitrary base change. -/
@[simp]
theorem _root_.ExteriorAlgebra.baseChangeEquiv_symm_map_projectiveDeterminant :
    (projectiveDeterminant A (A ⊗[R] M)).map
      (ExteriorAlgebra.baseChangeEquiv R M A).symm.toLinearMap =
      (projectiveDeterminant R M).baseChange A := by
  rw [projectiveDeterminant_def, projectiveDeterminant_def, Submodule.map_iSup,
    Submodule.baseChange_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [Submodule.map_pointwise_smul, ExteriorAlgebra.baseChangeEquiv_symm_map_exteriorPower,
    ← algebraMap_rankIdempotent, Submodule.pointwise_smul_def, Submodule.pointwise_smul_def,
    Submodule.baseChange_map]
  congr 1
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  simp [TensorProduct.tmul_smul, -algebraMap_rankIdempotent]

variable (R M) in
/-- **Base change of the determinant line**, induced by the base change of exterior algebras.
Neither constant rank nor a flat coefficient map is required. -/
noncomputable def projectiveDeterminantBaseChangeEquiv :
    A ⊗[R] projectiveDeterminant R M ≃ₗ[A] projectiveDeterminant A (A ⊗[R] M) :=
  let f := (ExteriorAlgebra.baseChangeEquiv R M A).toLinearMap ∘ₗ
    (projectiveDeterminant R M).subtype.baseChange A
  have h : f.range = projectiveDeterminant A (A ⊗[R] M) := by
    dsimp only [f]
    rw [LinearMap.range_comp, ← AlgEquiv.toLinearEquiv_toLinearMap]
    exact (Submodule.map_symm_eq_iff (ExteriorAlgebra.baseChangeEquiv R M A).toLinearEquiv).mp
      (ExteriorAlgebra.baseChangeEquiv_symm_map_projectiveDeterminant A)
  LinearEquiv.ofBijective (f.codRestrict _ fun x ↦ h ▸ f.mem_range_self x)
    (Module.Invertible.bijective_of_surjective fun y ↦
      have hy : (y : ExteriorAlgebra A (A ⊗[R] M)) ∈ f.range := h.symm ▸ y.property
      have ⟨x, hx⟩ := hy
      ⟨x, Subtype.ext hx⟩)

@[simp]
theorem coe_projectiveDeterminantBaseChangeEquiv_tmul (a : A) (x : projectiveDeterminant R M) :
    (projectiveDeterminantBaseChangeEquiv R M A (a ⊗ₜ[R] x) :
      ExteriorAlgebra A (A ⊗[R] M)) =
      ExteriorAlgebra.baseChangeEquiv R M A (a ⊗ₜ[R] (x : ExteriorAlgebra R M)) := by
  simp [projectiveDeterminantBaseChangeEquiv]

end BaseChange

/-- An endomorphism acts on the determinant submodule of the exterior algebra by its
projective determinant, including over disconnected rings. -/
theorem _root_.LinearMap.map_exteriorAlgebra_eq_projectiveDet_smul_of_mem
    (f : Module.End R M) {x : ExteriorAlgebra R M} (hx : x ∈ projectiveDeterminant R M) :
    ExteriorAlgebra.map f x = LinearMap.projectiveDet f • x := by
  refine Module.eq_of_localization_maximal
    (fun P _ ↦ Localization.AtPrime P ⊗[R] ExteriorAlgebra R M)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) _ 1) _ _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  let y := ExteriorAlgebra.baseChangeEquiv R M A (1 ⊗ₜ[R] x)
  have hy : y ∈ projectiveDeterminant A (A ⊗[R] M) := by
    simpa only [coe_projectiveDeterminantBaseChangeEquiv_tmul, Submodule.coe_mk] using
      (projectiveDeterminantBaseChangeEquiv R M A (1 ⊗ₜ[R] ⟨x, hx⟩)).property
  -- At this prime the determinant line is a single homogeneous component.
  rw [projectiveDeterminant_constantRank (r := finrank A (A ⊗[R] M))
    (fun p ↦ by simp [rankAtStalk_eq_finrank_of_free])] at hy
  have h := LinearMap.congr_fun
    (LinearMap.map_exteriorPower_finrank_eq_det_smul (f.baseChange A)) ⟨y, hy⟩
  apply (ExteriorAlgebra.baseChangeEquiv R M A).injective
  have h' := congrArg (Submodule.subtype _) h
  rw [← LinearMap.projectiveDet_eq_det, LinearMap.projectiveDet_baseChange] at h'
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Submodule.coe_subtype,
    _root_.exteriorPower.coe_map] at h'
  simpa [y, TensorProduct.tmul_smul, ← algebraMap_smul A] using h'

/-- The action of endomorphisms of a finite projective module on its determinant line.
The monoid homomorphism records the identity and composition laws. -/
noncomputable def projectiveDeterminantMap :
    Module.End R M →* Module.End R (projectiveDeterminant R M) :=
  (algebraMap R (Module.End R (projectiveDeterminant R M))).toMonoidHom.comp
    LinearMap.projectiveDet

/-- On the determinant line, the action is multiplication by the scalar determinant. -/
@[simp]
theorem projectiveDeterminantMap_apply (f : Module.End R M) (x : projectiveDeterminant R M) :
    projectiveDeterminantMap f x = LinearMap.projectiveDet f • x := by
  simp [projectiveDeterminantMap]

/-- The scalar formula as an equality of operators on the determinant line. -/
theorem projectiveDeterminantMap_eq_smul_id (f : Module.End R M) :
    projectiveDeterminantMap f = LinearMap.projectiveDet f • LinearMap.id :=
  LinearMap.ext fun x ↦ by simp

/-- The determinant action is the restriction of the exterior-algebra map. -/
theorem coe_projectiveDeterminantMap_apply (f : Module.End R M) (x : projectiveDeterminant R M) :
    (projectiveDeterminantMap f x : ExteriorAlgebra R M) = ExteriorAlgebra.map f x := by
  rw [projectiveDeterminantMap_apply,
    LinearMap.map_exteriorAlgebra_eq_projectiveDet_smul_of_mem f x.property,
    Submodule.coe_smul_of_tower]

/-- Scalar extension of the determinant action agrees with the action of the extended map. -/
@[simp]
theorem projectiveDeterminantBaseChangeEquiv_baseChange_projectiveDeterminantMap
    (A : Type*) [CommRing A] [Algebra R A] (f : Module.End R M)
    (x : A ⊗[R] projectiveDeterminant R M) :
    projectiveDeterminantBaseChangeEquiv R M A ((projectiveDeterminantMap f).baseChange A x) =
      projectiveDeterminantMap (f.baseChange A) (projectiveDeterminantBaseChangeEquiv R M A x) := by
  simp [projectiveDeterminantMap_eq_smul_id, LinearMap.baseChange_smul,
    LinearMap.projectiveDet_baseChange, ← algebraMap_smul A]

end TauCeti
