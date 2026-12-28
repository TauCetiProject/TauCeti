/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Hom

/-!
# Inverses of fibrewise invertible Lie algebroid morphisms

A morphism `φ : A₁ → A₂` of Lie algebroids over the identity whose fibre maps are invertible is an
isomorphism: the fibrewise inverses form a smooth bundle map which is again a morphism of Lie
algebroids (`TauCeti.LieAlgebroid.Hom.symm`), inverse to `φ` on both sides
(`TauCeti.LieAlgebroid.Hom.symm_comp_self`, `TauCeti.LieAlgebroid.Hom.self_comp_symm`). In
particular, a Lie algebroid whose anchor is fibrewise invertible is isomorphic to the tangent
algebroid, by `TauCeti.LieAlgebroid.anchorHom`.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace TauCeti.LieAlgebroid.Hom

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {V₁ V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂}

/-- The inverse of a morphism of Lie algebroids over the identity whose fibre maps are invertible:
the bundle map of the fibrewise inverses. -/
def symm (φ : A₁.Hom A₂) (hφ : ∀ x, (φ.toBundleMap x).IsInvertible) : A₂.Hom A₁ where
  toBundleMap := ⟨fun x ↦ (φ.toBundleMap x).inverse,
    φ.toBundleMap.contMDiff.clm_bundle_inverse hφ⟩
  anchor_toBundleMap x v := by
    rw [← φ.anchor_toBundleMap]
    simp only [ContMDiffSection.coeFn_mk, (hφ x).self_apply_inverse]
  clmApply_bracket a b := by
    have h (c : Cₛ^∞⟮I; F₂, V₂⟯) : φ.toBundleMap.clmApply (ContMDiffSection.clmApply
        ⟨fun x ↦ (φ.toBundleMap x).inverse, φ.toBundleMap.contMDiff.clm_bundle_inverse hφ⟩ c) =
        c := by
      ext x
      simp only [ContMDiffSection.clmApply_apply, ContMDiffSection.coeFn_mk,
        (hφ x).self_apply_inverse]
    -- Both sides have the same image under `φ`, which is injective on sections.
    ext x
    have hx := congr($((h (A₂.bracket a b)).trans ((φ.clmApply_bracket _ _).trans
      (congrArg₂ (fun a b ↦ A₂.bracket a b) (h a) (h b))).symm) x)
    simp only [ContMDiffSection.clmApply_apply] at hx ⊢
    simpa only [(hφ x).inverse_apply_self] using congrArg (φ.toBundleMap x).inverse hx

variable (φ : A₁.Hom A₂) (hφ : ∀ x, (φ.toBundleMap x).IsInvertible)

@[simp]
theorem symm_toBundleMap_apply (x : M) :
    (φ.symm hφ).toBundleMap x = (φ.toBundleMap x).inverse :=
  (rfl)

/-- The inverse of a fibrewise invertible morphism of Lie algebroids is a left inverse. -/
@[simp]
theorem symm_comp_self : (φ.symm hφ).comp φ = Hom.id A₁ := by
  ext x v
  simp [(hφ x).inverse_apply_self]

/-- The inverse of a fibrewise invertible morphism of Lie algebroids is a right inverse. -/
@[simp]
theorem self_comp_symm : φ.comp (φ.symm hφ) = Hom.id A₂ := by
  ext x v
  simp [(hφ x).self_apply_inverse]

end TauCeti.LieAlgebroid.Hom
