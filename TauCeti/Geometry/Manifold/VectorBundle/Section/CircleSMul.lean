/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Smooth circle-valued maps acting on smooth sections

Let `W → M` be a smooth complex vector bundle and `v : M → S¹` a smooth circle-valued map. This file
bundles the multiplication `σ ↦ v σ` of smooth sections of `W` by `v` as an automorphism of the
module of smooth sections over the smooth real functions (`ContMDiffMap.circleSMulSectionEquiv`).
These are the gauge transformations of a complex line bundle, and of the twisted spinor bundles in
Seiberg–Witten theory.

## Main definitions

* `ContMDiffMap.circleSMulSectionEquiv`: multiplication of smooth sections by a smooth
  circle-valued map.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]

/-- **Multiplication of smooth sections by a smooth circle-valued map** `v`: the automorphism
`σ ↦ v σ` of the module of smooth sections of a complex vector bundle over the smooth real
functions, with inverse `σ ↦ v⁻¹ σ`. -/
def circleSMulSectionEquiv (v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    Cₛ^∞⟮I; F, W⟯ ≃ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, W⟯ where
  toFun σ := ⟨fun x ↦ (v x : ℂ) • σ x, v.contMDiff_coe_circle.smul_totalSpace σ.contMDiff⟩
  invFun σ := ⟨fun x ↦ ((v⁻¹) x : ℂ) • σ x,
    (v⁻¹).contMDiff_coe_circle.smul_totalSpace σ.contMDiff⟩
  map_add' σ τ := ContMDiffSection.ext fun x ↦ smul_add (v x : ℂ) (σ x) (τ x)
  map_smul' f σ := ContMDiffSection.ext fun x ↦ by
    simp only [RingHom.id_apply, ContMDiffSection.smul_apply, ContMDiffSection.coeFn_mk]
    exact smul_comm (v x : ℂ) (f x) (σ x)
  left_inv σ := ContMDiffSection.ext fun x ↦ by
    simp [ContMDiffSection.coeFn_mk, smul_smul]
  right_inv σ := ContMDiffSection.ext fun x ↦ by
    simp [ContMDiffSection.coeFn_mk, smul_smul]

/-- The automorphism `σ ↦ v σ` is computed in each fibre. -/
@[simp]
theorem circleSMulSectionEquiv_apply (v : C^∞⟮I, M; 𝓡 1, Circle⟯) (σ : Cₛ^∞⟮I; F, W⟯) (x : M) :
    circleSMulSectionEquiv v σ x = (v x : ℂ) • σ x :=
  (rfl)

end ContMDiffMap
