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
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Testing normal fields by integration

A continuous normal field along an immersion vanishes if its integral pairing with every
compactly supported smooth normal field is zero. We project ambient tangent sections to the
normal spaces and multiply by scalar test functions. The scalar fundamental lemma then detects
each value of the continuous field. The result applies to the mean curvature vector.
-/

public section

open Bundle Function MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] {f : M → N} {m n : ℕ∞ω} [ENat.LEInfty m] [IsManifold J (m + 1) N]

variable {μ : Measure M} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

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
  have hJm : (m : ℕ∞ω) ≤ ∞ := by exact ENat.LEInfty.out
  let : IsManifold J m N := IsManifold.of_le (n := m + 1) le_self_add
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := m) (F := F)
    (V := (TangentSpace J : N → Type _))
  let : ContMDiffVectorBundle m F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq J F m (U x)
  let Z (y : M) : TangentSpace J (f y) :=
    (orthogonalNormalSpace I J f y).starProjection (Y (f y))
  have hYn : ContMDiff I J.tangent m (fun y ↦ TotalSpace.mk' F (f y) (Y (f y))) :=
    hY.comp hfm
  have hYpb : ContMDiff I (I.prod 𝓘(ℝ, F)) m
      (fun y ↦ TotalSpace.mk' F (E := V) y (Y (f y))) :=
    (Pullback.contMDiff_iff f₀ hfm).mpr ⟨contMDiff_id, hYn⟩
  have hZpb : ContMDiff I (I.prod 𝓘(ℝ, F)) m
      (fun y ↦ TotalSpace.mk' F (E := V) y (Z y)) :=
    (contMDiff_starProjection_orthogonalNormalSpace (f := f₀) hf hinj hm).comp hYpb
  have hZn : ContMDiff I J.tangent m (fun y ↦ TotalSpace.mk' F (f y) (Z y)) :=
    ((Pullback.contMDiff_iff f₀ hfm).mp hZpb).2
  let g (y : M) : ℝ := ⟪U y, Z y⟫_ℝ
  have hg : Continuous g := hU.inner_bundle hZn.continuous
  have hgae : ∀ᵐ y ∂μ, g y = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hg.locallyIntegrable ?_
    intro φ hφ hφc
    have hX : ContMDiff I J.tangent m
        (fun y ↦ TotalSpace.mk' F (f y) (φ y • Z y)) :=
      ((Pullback.contMDiff_iff f₀ hfm).mp
        ((hφ.of_le hJm).smul_section hZpb)).2
    have hXn (y : M) : φ y • Z y ∈ orthogonalNormalSpace I J f y :=
      Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
    have hXc : IsCompact (closure {y | φ y • Z y ≠ 0}) := by
      refine hφc.of_isClosed_subset isClosed_closure (closure_mono fun y hy ↦ ?_)
      exact fun hyφ ↦ hy (by simp [hyφ])
    simpa only [g, real_inner_smul_right, smul_eq_mul] using h _ hX hXn hXc
  have hgzero := (hg.ae_eq_iff_eq μ continuous_const).mp hgae
  have hx : g x = 0 := congr_fun hgzero x
  have hz : Z x = U x := by
    dsimp only [Z]
    rw [hYx, Submodule.starProjection_eq_self_iff.mpr (hUn x)]
  exact inner_self_eq_zero.mp (by simpa only [g, hz] using hx)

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
