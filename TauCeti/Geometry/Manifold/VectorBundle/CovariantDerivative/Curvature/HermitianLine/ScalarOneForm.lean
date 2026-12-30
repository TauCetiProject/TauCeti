/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm

/-!
# Hermitian lines twisted by a real one-form

Let `(V, J, ∇)` be a Hermitian line and `θ` a real one-form. The connection `∇ + θ ⊗ J`
(`CovariantDerivative.smulRightOneForm`), in complex notation `∇ + i θ`, is again unitary, so
`(V, J, ∇ + θ ⊗ J)` is a Hermitian line. Every unitary connection on the line has this form
(`CovariantDerivative.IsHermitianLine.apply_eq_add_lineDifferenceForm_smul`).

## Main results

* `CovariantDerivative.IsHermitianLine.addOneForm_smulRightOneForm`: `∇ + θ ⊗ J` is unitary.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

/-- **A unitary connection twisted by a real one-form is unitary**: if `(V, J, ∇)` is a Hermitian
line, then so is `(V, J, ∇ + θ ⊗ J)`. -/
theorem addOneForm_smulRightOneForm (hL : cov.IsHermitianLine J) (θ : SmoothForm I M ℝ 1) :
    (cov.addOneForm (smulRightOneForm θ J)).IsHermitianLine J := by
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  exact (hL.isMetricCompatible.addOneForm_smulRightOneForm θ hL.inner_apply_left).isHermitianLine
    hL.finrank_eq_two hL.contMDiff hL.inner_apply_left hL.apply_apply

end CovariantDerivative.IsHermitianLine
