/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine

/-!
# Pairings of the curvature form of a Hermitian line with closed forms

Let `(V, J)` be a Hermitian line over an oriented manifold `M` without boundary. Two unitary
connections on `(V, J)` differ by `θ ⊗ J` for a smooth one-form `θ`
(`CovariantDerivative.lineDifferenceForm`), and their curvature forms differ by the exact form
`dθ` (`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_add_mextDeriv`). The wedge of an
exact form with a compactly supported closed form integrates to zero on a manifold without
boundary, so the pairing `∫_M f ∧ ζ` of the curvature form `f` with a compactly supported closed
form `ζ` does not depend on the unitary connection.

This is kept apart from `Curvature/HermitianLine.lean` so that the curvature file does not import
de Rham integration theory.

## Main results

* `CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_eq`:
  `∫_M f' ∧ ζ = ∫_M f ∧ ζ` for the curvature forms of any two unitary connections.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov cov' : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative cov' ∞] {J : Π x : M, V x →L[ℝ] V x} {l : ℕ}

/-- **The pairing of the curvature form with a compactly supported closed form does not depend on
the unitary connection**: on an oriented manifold without boundary, the curvature forms `f` and
`f'` of two unitary connections on a Hermitian line satisfy `∫_M f' ∧ ζ = ∫_M f ∧ ζ` for every
compactly supported closed form `ζ`. -/
theorem integralTopForm_lineCurvatureForm_wedge_eq (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov'.lineCurvatureForm J).wedge ζ.val) =
      integralTopForm o ((cov.lineCurvatureForm J).wedge ζ.val) := by
  let f' : SmoothForm I M ℝ 2 := ⟨_, hL'.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let f : SmoothForm I M ℝ 2 := ⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let θ : SmoothForm I M ℝ 1 :=
    ⟨_, (hL'.isSmoothForm_lineDifferenceForm hL).mem_smoothBundleForms⟩
  -- The curvature forms differ by the exterior derivative of the difference form.
  have hexact : f' - f ∈ exactForms I M 2 := by
    rw [exactForms_succ]
    refine ⟨θ, Subtype.ext ?_⟩
    simp only [θ, f', f, mextDerivₗ_apply, Submodule.coe_sub]
    rw [hL'.lineCurvatureForm_eq_add_mextDeriv hL, add_sub_cancel_left]
  exact integralTopForm_wedge_eq_of_sub_mem_exactForms o hexact hζ

end CovariantDerivative.IsHermitianLine
