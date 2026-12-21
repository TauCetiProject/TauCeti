/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# The skew endomorphism of a field of two-forms

Let `V` be a finite-rank Riemannian vector bundle and `φ` a field of real two-forms on its fibres.
The **skew endomorphism** of `φ` is the field `K` of endomorphisms metric-dual to it,
`φ(u, w) = ⟪K u, w⟫` (`TauCeti.Manifold.skewEndomorphism`): fibrewise it is the inverse of the
metric `v ↦ ⟪v, ·⟫` composed with the flat map `u ↦ φ(u, ·)`. It is the unique endomorphism with
this property (`TauCeti.Manifold.eq_skewEndomorphism_iff`). If the metric and `φ` are `C^n`,
so is `K` (`TauCeti.Manifold.contMDiff_skewEndomorphism`).

On an almost Hermitian manifold, with `V` the tangent bundle, the skew endomorphism of the Kähler
form is the almost complex structure, and the skew endomorphism of the curvature form of a line
bundle is the field `K` whose Hermitian part `-(J K + K J) / 2` is studied by Hamilton's maximum
principle (`CovariantDerivative.IsMetricCompatible.forall_le_apply_vecCons_self_apply`, which
takes `K` and its smoothness as hypotheses).
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.Manifold

section Fibrewise

variable {B : Type*} {V : B → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]

/-- **The skew endomorphism of a field of two-forms**: the field `K` of endomorphisms of the
fibres of a Riemannian bundle metric-dual to `φ`, `φ(u, w) = ⟪K u, w⟫`
(`TauCeti.Manifold.inner_skewEndomorphism_apply`). It is the inverse of the metric
`v ↦ ⟪v, ·⟫` composed with the flat map `u ↦ φ(u, ·)`. -/
def skewEndomorphism (φ : Π x : B, V x [⋀^Fin 2]→L[ℝ] ℝ) (x : B) : V x →L[ℝ] V x :=
  (innerSL ℝ (E := V x)).inverse ∘L ContinuousAlternatingMap.flatL ℝ (V x) ℝ (φ x)

/-- The skew endomorphism represents the two-form through the metric:
`⟪K u, w⟫ = φ(u, w)`. -/
@[simp]
theorem inner_skewEndomorphism_apply (φ : Π x : B, V x [⋀^Fin 2]→L[ℝ] ℝ) (x : B)
    [CompleteSpace (V x)] (u w : V x) :
    ⟪skewEndomorphism φ x u, w⟫ = φ x ![u, w] := by
  rw [← innerSL_apply_apply ℝ, skewEndomorphism, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.IsInvertible.self_apply_inverse InnerProductSpace.isInvertible_innerSL,
    ContinuousAlternatingMap.flatL_apply_apply]

/-- The skew endomorphism is the unique endomorphism representing the two-form through the
metric: `L = K` exactly when `φ(u, w) = ⟪L u, w⟫` for all `u` and `w`. -/
theorem eq_skewEndomorphism_iff {φ : Π x : B, V x [⋀^Fin 2]→L[ℝ] ℝ} {x : B}
    [CompleteSpace (V x)] {L : V x →L[ℝ] V x} :
    L = skewEndomorphism φ x ↔ ∀ u w, φ x ![u, w] = ⟪L u, w⟫ := by
  refine ⟨fun h u w ↦ by rw [h, inner_skewEndomorphism_apply], fun h ↦ ?_⟩
  ext u
  exact ext_inner_right ℝ fun w ↦ by rw [inner_skewEndomorphism_apply, h]

end Fibrewise

section Smooth

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- **The skew endomorphism of a `C^n` two-form is `C^n`.** On a Riemannian bundle with a `C^n`
metric, the skew endomorphism of a `C^n` field of two-forms is a `C^n` section of the
endomorphism bundle. -/
theorem contMDiff_skewEndomorphism {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F V]
    {φ : Π x : B, V x [⋀^Fin 2]→L[ℝ] ℝ}
    (hφ : ContMDiff IB (IB.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial B ℝ z) x (φ x))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) x
        (skewEndomorphism φ x)) := by
  -- The flat map `u ↦ φ(u, ·)` is a `C^n` field of bilinear forms: it pairs two sections to
  -- `φ` evaluated on them.
  have hflat : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun z ↦ V z →L[ℝ] V z →L[ℝ] ℝ) x
        (ContinuousAlternatingMap.flatL ℝ (V x) ℝ (φ x))) := fun x ↦
    contMDiffAt_bilinearField_of_apply₂ fun U W hU hW ↦ by
      have h := (hφ x).continuousAlternatingMap_bundle_apply (v := ![U, W]) fun i ↦ by
        fin_cases i
        exacts [hU, hW]
      simpa only [ContinuousAlternatingMap.flatL_apply_apply, Matrix.vec2_apply_apply] using
        (Bundle.Trivial.contMDiffAt_mk_iff.1 h).2
  exact IsContMDiffRiemannianBundle.contMDiff_innerSL_inverse.clm_bundle_comp hflat

end Smooth

end TauCeti.Manifold
