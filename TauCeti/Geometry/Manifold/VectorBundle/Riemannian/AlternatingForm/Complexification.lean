/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# The complexified Gram metric on complex-valued forms

The Gram metric `TauCeti.alternatingFormRiemannianMetric` on the bundle of real alternating forms
`Λᵏ T*M` complexifies to a Hermitian metric on `ℂ ⊗ Λᵏ T*M`. Reading a fibre element as a
complex-valued alternating form through `ContinuousAlternatingMap.complexificationEquiv`, this
Hermitian metric is the Hermitian Gram product `TauCeti.complexAlternatingFormInner` of
complex-valued forms (`TauCeti.inner_complexification_alternatingFormRiemannianMetric`).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- **The complexified Gram metric is the Hermitian Gram product of complex-valued forms.** On a
fibre of `ℂ ⊗ Λᵏ T*M`, the Hermitian metric complexifying the Gram metric of real forms is
`TauCeti.complexAlternatingFormInner` of the corresponding complex-valued forms. -/
theorem inner_complexification_alternatingFormRiemannianMetric (x : M)
    (v w : ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationNormedAddCommGroup x
    letI := (alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
      k).complexificationInnerProductSpace x
    ⟪v, w⟫_ℂ = complexAlternatingFormInner (TangentSpace I x) k
      (ContinuousAlternatingMap.complexificationEquiv v)
      (ContinuousAlternatingMap.complexificationEquiv w) := by
  refine ((alternatingFormRiemannianMetric E I (fun x : M ↦ TangentSpace I x) ∞
    k).complexificationInnerProductSpace_inner_eq_sesqComplexification x v w).trans ?_
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul z v =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c w =>
      simp [ContinuousAlternatingMap.complexificationEquiv_tmul,
        LinearMap.BilinForm.sesqComplexification_tmul_tmul, alternatingFormRiemannianMetric_inner,
        mul_assoc, mul_left_comm]

end TauCeti
