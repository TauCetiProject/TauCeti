/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Topology.VectorBundle.DiscSphere
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform metric bounds on compact time slabs

The compact reference unit tangent bundle controls both the size and the time variation of
the evolving metric. Compactness of the base gives the corresponding scalar curvature bounds.
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

private theorem exists_time_modulus {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {D : Set ℝ} (hD : IsCompact D)
    {f : ℝ × X → ℝ} (hf : ContinuousOn f (D ×ˢ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ D, ∀ u ∈ D, ∀ x ∈ K, |t - u| < δ → |f (t, x) - f (u, x)| < ε := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : C(D × K, ℝ) := ⟨fun z ↦ f (z.1.val, z.2.val),
    hf.comp_continuous (by fun_prop) (fun z ↦ ⟨z.1.property, z.2.property⟩)⟩
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.curry.continuous) ε hε
  refine ⟨δ, hδ, fun t ht u hu x hx htu ↦ ?_⟩
  have hdist : dist (⟨t, ht⟩ : D) ⟨u, hu⟩ < δ := by
    simpa only [Subtype.dist_eq, Real.dist_eq] using htu
  simpa only [ContinuousMap.curry_apply, F, ContinuousMap.coe_mk, Real.dist_eq] using
    (ContinuousMap.dist_apply_le_dist (f := F.curry ⟨t, ht⟩) (g := F.curry ⟨u, hu⟩)
      ⟨x, hx⟩).trans_lt (hmod hdist)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {a b : ℝ}

section Metric

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem continuousOn_metricDiagonal (hg : IsContinuousMetricFamilyOn g (Icc a b)) :
    ContinuousOn (fun z : ℝ × TotalSpace E (TangentSpace I : M → Type _) ↦
      (g z.1).inner z.2.proj z.2.snd z.2.snd) (Icc a b ×ˢ univ) :=
  hg.continuousOn_inner_comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
    continuous_snd.continuousOn continuous_snd.continuousOn

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
private theorem metricDiagonal_normalize (t : ℝ) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    (g t).inner x v v = (g t).inner x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) * ‖v‖ ^ 2 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- On a compact manifold, the metrics on a compact time slab have uniform positive lower
and finite upper bounds with respect to any continuous reference Riemannian bundle. -/
theorem _root_.TauCeti.IsContinuousMetricFamilyOn.exists_uniform_kinetic_bounds
    (hg : IsContinuousMetricFamilyOn g (Icc a b)) :
    ∃ m > 0, ∃ C > 0, ∀ t ∈ Icc a b, ∀ (x : M) (v : TangentSpace I x),
      m * ‖v‖ ^ 2 ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ C * ‖v‖ ^ 2 := by
  let K := {v : TotalSpace E (TangentSpace I : M → Type _) | ‖v.snd‖ = 1}
  have hK : IsCompact K := TauCeti.isCompact_setOf_norm_eq_bundle (r := fun _ ↦ 1) continuous_const
  have hc := (continuousOn_metricDiagonal hg).mono (prod_mono_right (subset_univ K))
  have hk := (isCompact_Icc (a := a) (b := b)).prod hK
  obtain ⟨m, hm, hlo⟩ := hk.exists_forall_le' hc (a := 0) (fun z hz ↦ by
    apply (g z.1).toRiemannianMetric.pos
    intro heq
    have hz' : ‖z.2.snd‖ = 1 := hz.2
    simp [heq] at hz')
  obtain ⟨N, hN⟩ := (hk.image_of_continuousOn hc).bddAbove
  refine ⟨m, hm, max 1 N, one_pos.trans_le (le_max_left _ _), fun t ht x v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hmem : (t, TotalSpace.mk' E x (‖v‖⁻¹ • v)) ∈ Icc a b ×ˢ K :=
    ⟨ht, norm_smul_inv_norm (𝕜 := ℝ) hv⟩
  rw [metricDiagonal_normalize t x v hv]
  exact ⟨mul_le_mul_of_nonneg_right (hlo _ hmem) (sq_nonneg _),
    mul_le_mul_of_nonneg_right ((hN (mem_image_of_mem _ hmem)).trans (le_max_right _ _))
      (sq_nonneg _)⟩

omit [T2Space M] in
/-- On a compact slab, the time variation of the kinetic quadratic form is uniformly small
relative to squared reference speed as the difference between the times tends to zero. -/
theorem _root_.TauCeti.IsContinuousMetricFamilyOn.exists_kinetic_time_modulus
    (hg : IsContinuousMetricFamilyOn g (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |t - u| < δ →
      ∀ (x : M) (v : TangentSpace I x),
        |(g t).inner x v v - (g u).inner x v v| ≤ ε * ‖v‖ ^ 2 := by
  let K := {v : TotalSpace E (TangentSpace I : M → Type _) | ‖v.snd‖ = 1}
  have hK : IsCompact K := TauCeti.isCompact_setOf_norm_eq_bundle (r := fun _ ↦ 1) continuous_const
  obtain ⟨δ, hδ, hmod⟩ := exists_time_modulus hK isCompact_Icc
    ((continuousOn_metricDiagonal hg).mono (prod_mono_right (subset_univ K))) hε
  refine ⟨δ, hδ, fun t ht u hu htu x v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have h := hmod t ht u hu (TotalSpace.mk' E x (‖v‖⁻¹ • v))
    (norm_smul_inv_norm (𝕜 := ℝ) hv) htu
  rw [metricDiagonal_normalize t x v hv, metricDiagonal_normalize u x v hv, ← sub_mul,
    abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
  exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)

end Metric

variable [I.Boundaryless]

/-- Scalar curvature of a smooth metric family on a compact slab is uniformly bounded. -/
theorem _root_.TauCeti.IsSmoothMetricFamilyOn.exists_uniform_scalar_bound
    (hg : IsSmoothMetricFamilyOn g (Icc a b)) :
    ∃ K > 0, ∀ t ∈ Icc a b, ∀ x : M, |(g t).scalarCurvature x| ≤ K := by
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (continuousOn_scalarCurvature_Icc g hg)
  exact ⟨max 1 N, one_pos.trans_le (le_max_left _ _), fun t ht x ↦
    (Real.norm_eq_abs _ ▸ hN (t, x) ⟨ht, mem_univ x⟩).trans (le_max_right _ _)⟩

/-- The scalar curvature varies uniformly continuously in time over a compact slab. -/
theorem _root_.TauCeti.IsSmoothMetricFamilyOn.exists_scalar_time_modulus
    (hg : IsSmoothMetricFamilyOn g (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |t - u| < δ →
      ∀ x : M, |(g t).scalarCurvature x - (g u).scalarCurvature x| < ε := by
  obtain ⟨δ, hδ, hmod⟩ := exists_time_modulus isCompact_univ isCompact_Icc
    (continuousOn_scalarCurvature_Icc g hg) hε
  exact ⟨δ, hδ, fun t ht u hu htu x ↦ hmod t ht u hu x (mem_univ _) htu⟩

end TauCeti.Manifold
