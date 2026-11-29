/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.FundamentalLemma
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic

/-!
# Testing normal fields by integration

A continuous normal field along an immersion vanishes if its integral pairing with every
compactly supported smooth normal field is zero. Projecting test sections of the pulled-back tangent
bundle to the normal spaces gives the hypotheses of the bundle fundamental lemma. The result
applies to the mean curvature vector.
-/

public section

open Bundle Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N} {m n : ℕ∞ω} [ENat.LEInfty m] [IsManifold J (m + 1) N]

variable {μ : Measure M} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [FiniteDimensional ℝ F] in
/-- A continuous normal field along an immersion is zero iff its pairing with every compactly
supported `C^m` normal field integrates to zero. The ambient metric is `C^m`, and the immersion is
at least `C^(m+1)`. The ambient manifold is `C^(m+1)`. -/
theorem forall_normalField_eq_zero_iff_forall_integral_inner_eq_zero
    (hf : ContMDiff I J n f) (hinj : ∀ x, Injective (mfderiv I J f x))
    (hm : m + 1 ≤ n) :
    let _ : IsManifold J 1 N := IsManifold.of_le (n := m + 1) le_add_self
    ∀ [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
      [IsContMDiffRiemannianBundle J m F (fun y : N ↦ TangentSpace J y)]
      {U : ∀ x, TangentSpace J (f x)}
      (_hU : Continuous (fun x ↦ TotalSpace.mk' F (f x) (U x)))
      (_hUn : ∀ x, U x ∈ orthogonalNormalSpace I J f x),
      (∀ x, U x = 0) ↔
        ∀ X : ∀ x, TangentSpace J (f x),
          ContMDiff I J.tangent m (fun x ↦ TotalSpace.mk' F (f x) (X x)) →
          (∀ x, X x ∈ orthogonalNormalSpace I J f x) →
          IsCompact (closure {x | X x ≠ 0}) →
          ∫ x, ⟪U x, X x⟫_ℝ ∂μ = 0 := by
  intro hJ _ _ U hU hUn
  let : IsManifold J 1 N := hJ
  constructor
  · intro h X _ _ _
    simp [h]
  intro h x
  let f₀ : C(M, N) := ⟨f, hf.continuous⟩
  let V := f₀ *ᵖ (TangentSpace J)
  have hfm : ContMDiff I J m f := hf.of_le (le_self_add.trans hm)
  let : IsManifold J m N := IsManifold.of_le (n := m + 1) le_self_add
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := m) (F := F)
    (V := (TangentSpace J : N → Type _))
  let : ContMDiffVectorBundle m F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let : ContMDiffVectorBundle m F V I := Bundle.Pullback.contMDiffVectorBundle (f := f₀) hfm
  let P (y : M) := (orthogonalNormalSpace I J f y).starProjection
  let proj (p : TotalSpace F V) : TotalSpace F V := ⟨p.proj, P p.proj p.snd⟩
  have hproj : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) m proj :=
    contMDiff_starProjection_orthogonalNormalSpace (f := f₀) hf hinj hm
  let η (y : M) : V y →L[ℝ] ℝ := (innerSL ℝ (U y)).comp (P y)
  have hηapply (y : M) (v : V y) : η y v = ⟪U y, P y v⟫_ℝ := rfl
  have hη : Continuous (fun p : TotalSpace F V ↦ η p.proj p.snd) := by
    have hU' := hU.comp (Pullback.continuous_proj F (TangentSpace J) f₀)
    have hP' := (Pullback.continuous_lift F (TangentSpace J) f₀).comp hproj.continuous
    simp only [hηapply]
    exact hU'.inner_bundle hP'
  have htest (s : Cₛ^m⟮I; F, V⟯) (hsc : IsCompact s.tsupport) :
      ∫ y, η y (s y) ∂μ = 0 := by
    let L (y : M) : V y →ₗ[ℝ] V y := (P y).toLinearMap
    let X := ContMDiffSection.mapLinearMap L hproj s
    let Xval (y : M) : TangentSpace J (f y) := X y
    have hXval (y : M) : Xval y = P y (s y) :=
      ContMDiffSection.mapLinearMap_apply L hproj s y
    have hXs : ContMDiff I J.tangent m (fun y ↦ TotalSpace.mk' F (f y) (Xval y)) := by
      simpa only [Xval, Pullback.lift, f₀, ContinuousMap.coe_mk, ModelWithCorners.tangent] using
        ((Pullback.contMDiff_iff f₀ hfm).mp X.contMDiff).2
    have hXn (y : M) : Xval y ∈ orthogonalNormalSpace I J f y := by
      rw [hXval]
      exact Submodule.starProjection_apply_mem _ _
    have hXc : IsCompact (closure {y | Xval y ≠ 0}) := by
      have hX : X ∈ ContMDiffSection.compactlySupported I F m V :=
        ContMDiffSection.mapLinearMap_mem_compactlySupported L hproj
          (ContMDiffSection.mem_compactlySupported.mpr hsc)
      have hsupp := ContMDiffSection.mem_compactlySupported.mp hX
      rw [ContMDiffSection.tsupport_def] at hsupp
      convert hsupp using 2
      rfl
    simpa only [hηapply, hXval] using h Xval hXs hXn hXc
  have hz := isOpen_univ.eq_zero_of_integral_clm_apply_contMDiffSection_eq_zero
    (μ := μ) (n := m) hη.continuousOn (fun s hsc _ ↦ htest s hsc) x (mem_univ x)
  have hx : ⟪U x, P x (U x)⟫_ℝ = 0 :=
    (hηapply x (U x)).symm.trans (DFunLike.congr_fun hz (U x))
  have hPx : P x (U x) = U x := Submodule.starProjection_eq_self_iff.mpr (hUn x)
  rw [hPx] at hx
  exact inner_self_eq_zero.mp hx

/-- An immersion with continuous mean curvature has zero mean curvature exactly when its
integral pairing with every compactly supported `C^m` normal field vanishes. The ambient manifold
is at least `C²` to define the mean curvature and `C^(m+1)` for the test fields. -/
theorem forall_immersionMeanCurvatureVector_eq_zero_iff_forall_integral_inner_eq_zero
    [IsManifold J 2 N] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J m F (fun y : N ↦ TangentSpace J y)]
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    (hf : ContMDiff I J n f) (hinj : ∀ x, Injective (mfderiv I J f x))
    (hm : m + 1 ≤ n)
    (hH : Continuous (fun x ↦ TotalSpace.mk' F (f x)
      (immersionMeanCurvatureVector (I := I) cov f x))) :
    (∀ x, immersionMeanCurvatureVector (I := I) cov f x = 0) ↔
      ∀ X : ∀ x, TangentSpace J (f x),
        ContMDiff I J.tangent m (fun x ↦ TotalSpace.mk' F (f x) (X x)) →
        (∀ x, X x ∈ orthogonalNormalSpace I J f x) →
        IsCompact (closure {x | X x ≠ 0}) →
        ∫ x, ⟪immersionMeanCurvatureVector (I := I) cov f x, X x⟫_ℝ ∂μ = 0 :=
  forall_normalField_eq_zero_iff_forall_integral_inner_eq_zero hf hinj hm hH
    (fun _ ↦ immersionMeanCurvatureVector_mem)

end TauCeti
