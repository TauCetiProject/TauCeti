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
form `ζ` does not depend on the unitary connection. Over a closed four-manifold, neither does the
self-pairing `∫_M f ∧ f`.

This is kept apart from `Curvature/HermitianLine.lean` so that the curvature file does not import
de Rham integration theory.

## Main results

* `CovariantDerivative.IsHermitianLine.lineCurvatureForm_sub_mem_exactForms`: the curvature forms
  of any two unitary connections differ by an exact form.
* `CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_eq`:
  `∫_M f' ∧ ζ = ∫_M f ∧ ζ` for the curvature forms of any two unitary connections.
* `CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_self_eq`:
  `∫_M f' ∧ f' = ∫_M f ∧ f` on a closed four-manifold.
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

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- **The de Rham class of the curvature form does not depend on the unitary connection**: the
curvature forms `f` and `f'` of two unitary connections on a Hermitian line differ by an exact form,
the exterior derivative of their difference form. -/
theorem lineCurvatureForm_sub_mem_exactForms (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) {f f' : SmoothForm I M ℝ 2}
    (hf : f.val = cov.lineCurvatureForm J) (hf' : f'.val = cov'.lineCurvatureForm J) :
    f' - f ∈ exactForms I M 2 := by
  let θ : SmoothForm I M ℝ 1 :=
    ⟨_, (hL'.isSmoothForm_lineDifferenceForm hL).mem_smoothBundleForms⟩
  rw [exactForms_succ]
  refine ⟨θ, Subtype.ext ?_⟩
  simp only [θ, mextDerivₗ_apply, Submodule.coe_sub]
  rw [hf, hf', hL'.lineCurvatureForm_eq_add_mextDeriv hL, add_sub_cancel_left]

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
  exact integralTopForm_wedge_eq_of_sub_mem_exactForms o
    (lineCurvatureForm_sub_mem_exactForms hL hL' rfl rfl : f' - f ∈ exactForms I M 2) hζ

/-- **The self-pairing of the curvature form does not depend on the unitary connection**: on a
closed oriented four-manifold, the curvature forms `f` and `f'` of two unitary connections on a
Hermitian line satisfy `∫_M f' ∧ f' = ∫_M f ∧ f`. -/
theorem integralTopForm_lineCurvatureForm_wedge_self_eq [CompactSpace M]
    (hL : cov.IsHermitianLine J) (hL' : cov'.IsHermitianLine J)
    (o : Manifold.Orientation I M (Fin (2 + 2))) :
    integralTopForm o ((cov'.lineCurvatureForm J).wedge (cov'.lineCurvatureForm J)) =
      integralTopForm o ((cov.lineCurvatureForm J).wedge (cov.lineCurvatureForm J)) := by
  let f' : SmoothForm I M ℝ 2 := ⟨_, hL'.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let f : SmoothForm I M ℝ 2 := ⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  exact integralTopForm_wedge_self_eq_of_sub_mem_exactForms o (φ := f) (ψ := f')
    ((mem_compactlySupportedClosedForms I).2 ⟨by simp [compactlySupportedForms_eq_top],
      (mem_closedForms I _).2 hL.mextDeriv_lineCurvatureForm⟩)
    (by simp [compactlySupportedForms_eq_top])
    (lineCurvatureForm_sub_mem_exactForms hL hL' rfl rfl)

end CovariantDerivative.IsHermitianLine
