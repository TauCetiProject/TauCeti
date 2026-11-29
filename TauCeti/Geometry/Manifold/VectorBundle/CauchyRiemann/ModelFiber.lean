/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ModelFiber

/-!
# Changing the coefficient model of a real Cauchy–Riemann operator

The real Cauchy–Riemann predicate for a given operator is preserved when the model fibre
of its coefficient bundle changes by a fixed continuous linear equivalence.
-/

public noncomputable section

open Bundle Topology
open scoped ContDiff Manifold

namespace TauCeti.IsRealCauchyRiemannOperator

variable {M H X F G : Type*} [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {I : ModelWithCorners ℝ X H} [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [TopologicalSpace (TotalSpace G V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {j : SmoothAlmostComplexStructure I M}
  {D : (∀ x, V x) → ∀ x, TangentSpace I x →L[ℝ] V x}

/-- A fixed change of the model fibre of the coefficient bundle preserves the real
Cauchy–Riemann property of the same pointwise operator. -/
theorem ofModelFiberContinuousLinearEquiv (hD : IsRealCauchyRiemannOperator F j D)
    (L : F ≃L[ℝ] G) (hi : IsInducing fun p : TotalSpace G V ↦ TotalSpace.mk' F p.proj p.snd) :
    letI : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
    letI : VectorBundle ℝ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
    IsRealCauchyRiemannOperator G j D := by
  let : FiberBundle G V := FiberBundle.ofModelFiberHomeomorph F L.toHomeomorph hi
  let : VectorBundle ℝ G V := VectorBundle.ofModelFiberContinuousLinearEquiv F L hi
  change IsRealCauchyRiemannOperator G j D
  refine ⟨hD.isZeroOneForm, ?_, ?_⟩
  · intro a b x ha hb
    exact hD.add ((mdifferentiableAt_modelFiber_section_iff L hi).mp ha)
      ((mdifferentiableAt_modelFiber_section_iff L hi).mp hb)
  · intro a f x ha hf
    exact hD.leibniz ((mdifferentiableAt_modelFiber_section_iff L hi).mp ha) hf

end TauCeti.IsRealCauchyRiemannOperator
