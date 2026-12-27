/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Degree-two forms as sections of the bundle of bilinear maps

A smooth two-form `φ` with values in a vector bundle `V` gives the fibrewise bilinear maps
`(u, v) ↦ φ(u, v)`, which form a smooth section of the bundle `Hom(TM, Hom(TM, V))`
(`TauCeti.SmoothBundleForm.toBilinearSection`). A connection on `V` and one on the tangent bundle
induce a connection on this bundle, so this is the form in which two-forms are differentiated
covariantly.

## Main definitions

* `TauCeti.SmoothBundleForm.toBilinearSection`: the linear map from smooth `V`-valued two-forms to
  smooth sections of `Hom(TM, Hom(TM, V))`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothBundleForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The bilinear map `(u, v) ↦ φ(u, v)` of a two-form at a point. -/
private def bilinearAt (φ : SmoothBundleForm I F V 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x :=
  (φ.val x).toAlternatingMap.toMultilinearMap.toBilinMap.toContinuousBilinearMap

omit [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
private theorem bilinearAt_apply (φ : SmoothBundleForm I F V 2) (x : M) (u v : TangentSpace I x) :
    bilinearAt φ x u v = φ.val x ![u, v] := by
  simp [bilinearAt]

/-- A smooth `V`-valued two-form `φ`, read as the smooth section `x ↦ ((u, v) ↦ φ_x(u, v))` of the
bundle `Hom(TM, Hom(TM, V))`. -/
def toBilinearSection : SmoothBundleForm I F V 2 →ₗ[ℝ]
    Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] F,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x⟯ where
  toFun φ := ⟨bilinearAt φ, (Manifold.contMDiff_hom_iff _).2 fun _ hX ↦
    (Manifold.contMDiff_hom_iff _).2 fun _ hY ↦ by
      simpa only [bilinearAt_apply, eval₂_apply] using φ.contMDiff_eval₂ hX hY⟩
  map_add' φ ψ := by
    ext x u v
    simp [bilinearAt_apply]
  map_smul' c φ := by
    ext x u v
    simp [bilinearAt_apply]

/-- The section of bilinear maps of `φ` evaluates two tangent vectors as `φ` does. -/
@[simp]
theorem toBilinearSection_apply_apply (φ : SmoothBundleForm I F V 2) (x : M)
    (u v : TangentSpace I x) : toBilinearSection φ x u v = φ.val x ![u, v] :=
  bilinearAt_apply φ x u v

end TauCeti.SmoothBundleForm
