/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Formal adjoints with zero connection difference

At a point where a real Cauchy–Riemann operator coincides with the `(0,1)` part of its
reference connection, its formal adjoint there is the formal adjoint of the connection.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.IsRealCauchyRiemannOperator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {j : SmoothAlmostComplexStructure I M}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F j D) (cov : _root_.CovariantDerivative I F V)

/-- At a point where the zeroth-order term vanishes, the operator's formal adjoint equals the
connection's formal adjoint. -/
theorem formalAdjoint_eq_covariantDerivative_formalAdjoint_of_difference_eq_zero
    (η : Π x : M, TangentSpace I x →L[ℝ] V x) (x : M)
    (h : hD.difference (cov.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart j)
      x = 0) :
    hD.formalAdjoint cov η x = cov.formalAdjoint (leviCivitaConnection I M) η x := by
  refine ext_inner_right ℝ fun e ↦ ?_
  rw [hD.inner_formalAdjoint cov η x e, h, zero_apply,
    ContinuousLinearMap.hilbertSchmidtInner_zero_right, add_zero]

end TauCeti.IsRealCauchyRiemannOperator
