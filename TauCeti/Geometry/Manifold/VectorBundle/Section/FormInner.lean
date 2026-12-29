/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric

/-!
# Pointwise inner products of sections of bundles of vector-valued forms

Let `M` carry a smooth Riemannian metric and `V` be a smooth Riemannian vector bundle over `M`. The
`V`-valued one-forms, sections of `Hom(TM, V)`, carry the Hilbert–Schmidt inner product, and the
`V`-valued two-forms carry the inner product `TauCeti.valuedFormInner`, in which `eᵢ ∧ eⱼ` for
`i < j` is orthonormal. For smooth sections both pointwise inner products are continuous, and a
compactly supported section whose `L²` norm vanishes, for a measure that is positive on nonempty
open sets, is zero.

## Main results

* `ContMDiffSection.continuous_valuedFormInner_two`: the pointwise inner product of two smooth
  two-forms is continuous.
* `ContMDiffSection.eq_zero_of_integral_valuedFormInner_self_eq_zero`,
  `ContMDiffSection.eq_zero_of_integral_hilbertSchmidtInner_self_eq_zero`: the `L²` inner products
  of compactly supported two-forms and one-forms are definite.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I ∞ F V]

/-- The metric contraction of two smooth one-forms with values in a bundle carrying a smooth metric
`g` is continuous. -/
private theorem continuous_sum_inner {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [FiberBundle F' W] [VectorBundle ℝ F' W]
    (g : ContMDiffRiemannianMetric I ∞ F' W)
    (A B : Cₛ^∞⟮I; E →L[ℝ] F', fun x : M ↦ TangentSpace I x →L[ℝ] W x⟯) :
    Continuous fun x ↦ ∑ i, g.inner x (A x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (B x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : RiemannianBundle W := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ F' W := ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  simpa only [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ _),
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle] using
    (A.contMDiff.hilbertSchmidtInner_bundle B.contMDiff).continuous

/-- The pointwise inner product of two smooth `V`-valued two-forms is continuous. -/
theorem continuous_valuedFormInner_two [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (φ ψ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯) :
    Continuous fun x ↦ valuedFormInner (TangentSpace I x) (V x) 2 (φ x) (ψ x) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  refine ((continuous_sum_inner (hilbertSchmidtRiemannianMetric I M ∞ F V)
    (SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection φ))
    (SmoothBundleForm.toBilinearSection (SmoothBundleForm.ofContMDiffSection ψ))).const_mul
      (2⁻¹ : ℝ)).congr fun x ↦ ?_
  have h := two_mul_valuedFormInner_two_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x))
    (φ x) (ψ x)
  simp only [hilbertSchmidtRiemannianMetric_inner,
    ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ (TangentSpace I x)),
    SmoothBundleForm.toBilinearSection_apply_apply, SmoothBundleForm.coe_ofContMDiffSection]
  linear_combination -h / 2

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  [μ.IsOpenPosMeasure]

/-- The `L²` inner product of compactly supported two-forms is definite. -/
theorem eq_zero_of_integral_valuedFormInner_self_eq_zero [T2Space M]
    [ContMDiffVectorBundle ∞ F V I]
    {φ : Cₛ^∞⟮I; E [⋀^Fin 2]→L[ℝ] F, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] V x⟯}
    (hφ : IsCompact φ.tsupport)
    (h : ∫ x, valuedFormInner (TangentSpace I x) (V x) 2 (φ x) (φ x) ∂μ = 0) : φ = 0 := by
  refine ContMDiffSection.ext fun x ↦ by_contra fun hx ↦ ?_
  have hsupp : HasCompactSupport fun x ↦ valuedFormInner (TangentSpace I x) (V x) 2 (φ x) (φ x) :=
    .intro' hφ φ.isClosed_tsupport fun x hx ↦ by simp [φ.eq_zero_of_notMem_tsupport hx]
  exact ((continuous_valuedFormInner_two φ φ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := μ) (x := x) hsupp (fun _ ↦ valuedFormInner_self_nonneg _)
    (by simpa using hx)).ne' h

/-- The `L²` inner product of compactly supported one-forms is definite. -/
theorem eq_zero_of_integral_hilbertSchmidtInner_self_eq_zero
    {α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯}
    (hα : IsCompact α.tsupport) (h : ∫ x, (α x).hilbertSchmidtInner (α x) ∂μ = 0) : α = 0 := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  -- Transport `α` to the bundle `Hom(TM, V)` with its Hilbert–Schmidt metric.
  set g := (hilbertSchmidtRiemannianMetric I M ∞ F V).toContinuousRiemannianMetric
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E →L[ℝ] F) (V := WithFiberMetric g)
  refine (WithFiberMetric.contMDiffSectionEquiv g).injective ?_
  rw [map_zero]
  refine ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ) (by simpa using hα) ?_
  simpa only [WithFiberMetric.contMDiffSectionEquiv_apply, WithFiberMetric.inner_toWithFiberMetric,
    g, ContMDiffRiemannianMetric.toContinuousRiemannianMetric_inner,
    hilbertSchmidtRiemannianMetric_inner] using h

end ContMDiffSection
