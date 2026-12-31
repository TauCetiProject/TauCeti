/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex

/-!
# The complexified codifferential on complex-valued forms

On an oriented Riemannian manifold `M` of dimension `m = k + 1 + l`, the codifferential of
sections `TauCeti.codifferentialSection` complexifies to an operator `d*_ℂ` between the smooth
sections of the complexified form bundles `ℂ ⊗ Λᵏ⁺¹ T*M` and `ℂ ⊗ Λᵏ T*M`. Under the
identification `TauCeti.complexifiedFormSectionEquiv` of these sections with complex-valued smooth
forms, it is the codifferential `TauCeti.SmoothForm.complexCodifferential` of complex-valued forms
(`TauCeti.complexifiedFormSectionEquiv_complexifyLinearMap_codifferentialSection`), as the
complexified exterior derivative is the exterior derivative of complex-valued forms
(`TauCeti.complexifiedFormSectionEquiv_complexifyLinearMap_mextDerivSection`).
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- **The identification intertwines the codifferentials**: the form of `d*_ℂ σ` is the
codifferential of the form of `σ`. -/
@[simp]
theorem complexifiedFormSectionEquiv_complexifyLinearMap_codifferentialSection
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifiedFormSectionEquiv I M k (complexifyLinearMap (codifferentialSection o hkl) σ) =
      SmoothForm.complexCodifferential o hkl (complexifiedFormSectionEquiv I M (k + 1) σ) := by
  rw [complexifiedFormSectionEquiv_apply, complexifiedFormSectionEquiv_apply,
    complexifyLinearMap_apply]
  simp [ofContMDiffSection_codifferentialSection]

end TauCeti
