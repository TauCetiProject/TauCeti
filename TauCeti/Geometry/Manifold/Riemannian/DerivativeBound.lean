/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Compactness.Compact

/-!
# Bounds for manifold derivatives on compact sets

For a `C¹` map between manifolds with continuous Riemannian metrics, the operator norm of its
derivative is bounded over any compact subset of the source. This supplies the derivative bounds
for hyperbolic sets under conjugacy.

The same holds for the differential `mvfderiv I f` of a `C¹` map `f` into a normed space, which
need not carry an inner product (`IsCompact.exists_pos_bound_norm_mvfderiv`);
for instance for an extended chart, whose differential reads tangent vectors in the model space,
on the part of its source mapped into a compact subset of its target
(`IsCompact.exists_pos_forall_norm_mvfderiv_extChartAt_le`).

Over a compact set where the identifications `T_xM = E` of the tangent spaces with the model space
are continuous, a continuous Riemannian metric is uniformly equivalent to the norm of `E`
(`IsCompact.exists_norm_tangentSpace_le`).
-/

public section

open Bundle ContinuousLinearMap Filter Set
open scoped ContDiff Manifold Topology

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]

/-- The operator norm of the derivative between manifolds with continuous Riemannian metrics is
locally bounded near a point where the map is `C¹`. -/
theorem ContMDiffAt.exists_eventually_norm_mfderiv_le {f : M → N} {x₀ : M}
    (hf : ContMDiffAt I J 1 f x₀) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ‖mfderiv I J f x‖ ≤ C := by
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt F (TangentSpace J) (f x₀)
  let A := inTangentCoordinates I J id f (mfderiv I J f) x₀
  have hA : ContinuousAt A x₀ := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have hcont : ContinuousAt f x₀ := hf.continuousAt
  have he : e.baseSet ∈ 𝓝 x₀ :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have he' : e'.baseSet ∈ 𝓝 (f x₀) :=
    e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f x₀))
  obtain ⟨C, -, hCe⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) x₀
  obtain ⟨D, hD, hDe⟩ := eventually_norm_symmL_trivializationAt_lt F (TangentSpace J) (f x₀)
  refine ⟨D * (‖A x₀‖ + 1) * C, ?_⟩
  filter_upwards [he, hcont.eventually_mem he', hCe,
    hcont.eventually hDe,
    hA.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx hx' hCx hDx hAx
  have hcoord : mfderiv I J f x =
      ((e'.symmL ℝ (f x)).comp (A x)).comp (e.continuousLinearMapAt ℝ x) := by
    ext v
    simp only [A, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, id_eq]
    rw [e.symmL_continuousLinearMapAt hx, e'.symmL_continuousLinearMapAt hx']
  rw [hcoord]
  calc
    _ ≤ ‖(e'.symmL ℝ (f x)).comp (A x)‖ * ‖e.continuousLinearMapAt ℝ x‖ := opNorm_comp_le _ _
    _ ≤ (‖e'.symmL ℝ (f x)‖ * ‖A x‖) * ‖e.continuousLinearMapAt ℝ x‖ :=
      mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (opNorm_nonneg _)
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul hDx.le hAx.le (opNorm_nonneg _) hD.le) hCx.le
        (opNorm_nonneg _) (by positivity)

/-- The operator norm of the derivative of a `C¹` map between manifolds with continuous
Riemannian metrics is uniformly bounded on a compact set on which it is `C¹` at every point. -/
theorem IsCompact.exists_pos_bound_norm_mfderiv {f : M → N} {K : Set M}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContMDiffAt I J 1 f x) :
    ∃ C > 0, ∀ x ∈ K, ‖mfderiv I J f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
    (p := fun C x ↦ ‖mfderiv I J f x‖ ≤ C) (fun _ _ hab _ h ↦ h.trans hab)
    (fun x hx ↦ (hf x hx).exists_eventually_norm_mfderiv_le.imp fun _ h ↦
      h.filter_mono nhdsWithin_le_nhds)
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _),
    fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

/-- The operator norm of the differential `mvfderiv I f` of a map `f` into a normed space is locally
bounded near a point where `f` is `C¹`, for a continuous Riemannian metric on the source. The norm
of the target need not come from an inner product. -/
theorem ContMDiffAt.exists_eventually_norm_mvfderiv_le {f : M → F} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 1 f x₀) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ‖mvfderiv I f x‖ ≤ C := by
  let e := trivializationAt E (TangentSpace I) x₀
  let A := inTangentCoordinates I 𝓘(ℝ, F) id f (mfderiv I 𝓘(ℝ, F) f) x₀
  have hA : ContinuousAt A x₀ := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have he : e.baseSet ∈ 𝓝 x₀ :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  obtain ⟨C, -, hCe⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) x₀
  refine ⟨(‖A x₀‖ + 1) * C, ?_⟩
  filter_upwards [he, hCe, hA.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx hCx hAx
  have hcoord : mvfderiv I f x = (A x).comp (e.continuousLinearMapAt ℝ x) := by
    ext v
    simp only [A, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, id_eq]
    rw [e.symmL_continuousLinearMapAt hx, TangentBundle.continuousLinearMapAt_model_space,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    -- The right side applies the identity `1` of `F` to a vector of `TangentSpace 𝓘(ℝ, F) (f x)`,
    -- which is `F` by definition; `rw` cannot remove this `1` across the type synonym.
    exact NormedSpace.fromTangentSpace_apply (f x) _
  rw [hcoord]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul hAx.le hCx.le (opNorm_nonneg _) (by positivity))

/-- The operator norm of the differential `mvfderiv I f` of a map `f` into a normed space is
uniformly bounded on a compact set on which `f` is `C¹` at every point, for a continuous Riemannian
metric on the source. The norm of the target need not come from an inner product. -/
theorem IsCompact.exists_pos_bound_norm_mvfderiv {f : M → F} {K : Set M}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ, F) 1 f x) :
    ∃ C > 0, ∀ x ∈ K, ‖mvfderiv I f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
    (p := fun C x ↦ ‖mvfderiv I f x‖ ≤ C) (fun _ _ hab _ h ↦ h.trans hab)
    (fun x hx ↦ (hf x hx).exists_eventually_norm_mvfderiv_le.imp fun _ h ↦
      h.filter_mono nhdsWithin_le_nhds)
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _),
    fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

/-- The differential of the extended chart at `y` is uniformly bounded on the part of its source
that it maps into a compact subset `K` of its target, for a continuous Riemannian metric on `M`. -/
theorem IsCompact.exists_pos_forall_norm_mvfderiv_extChartAt_le
    {K : Set E} (hK : IsCompact K) (y : M) (hKe : K ⊆ (extChartAt I y).target) :
    ∃ C > 0, ∀ y' ∈ (extChartAt I y).source ∩ extChartAt I y ⁻¹' K,
      ‖mvfderiv I (extChartAt I y) y'‖ ≤ C := by
  have hS : IsCompact ((extChartAt I y).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm y).mono hKe)
  obtain ⟨C, hC0, hC⟩ := hS.exists_pos_bound_norm_mvfderiv (f := extChartAt I y) <| by
    rintro _ ⟨z, hz, rfl⟩
    exact contMDiffAt_extChartAt' (extChartAt_source I y ▸ (extChartAt I y).map_target (hKe hz))
  exact ⟨C, hC0, fun y' hy' ↦ hC y' ⟨_, hy'.2, (extChartAt I y).left_inv hy'.1⟩⟩

/-- **A continuous metric is uniformly equivalent to the norm of the model space** over a compact
set `K` where the identifications `T_xM = E` are continuous, that is, where `(x, v) ↦ v ∈ T_xM` is
continuous on `K × E`. The norm `‖(show TangentSpace I x from v)‖` is that of the metric at `x`,
and `‖v‖` that of `E`. -/
theorem IsCompact.exists_norm_tangentSpace_le [FiniteDimensional ℝ E] {K : Set M}
    (hK : IsCompact K)
    (hcont : ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) (K ×ˢ univ)) :
    ∃ C > 0, ∀ x ∈ K, ∀ v : E,
      ‖(show TangentSpace I x from v)‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖(show TangentSpace I x from v)‖ := by
  -- The norm of the metric, as a function on `M × E`.
  let φ : M × E → ℝ := fun q ↦ ‖(show TangentSpace I q.1 from q.2)‖
  have hφ : ContinuousOn φ (K ×ˢ univ) := by
    have h := (hcont.inner_bundle (F := E) (E := (TangentSpace I : M → Type _)) hcont).sqrt
    refine h.congr fun q _ ↦ ?_
    exact ((congrArg Real.sqrt (real_inner_self_eq_norm_sq (F := TangentSpace I q.1) q.2)).trans
      (Real.sqrt_sq (norm_nonneg _))).symm
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : E) 1) := hK.prod (isCompact_sphere _ _)
  have hφS : ContinuousOn φ (K ×ˢ Metric.sphere (0 : E) 1) :=
    hφ.mono (prod_mono_right (subset_univ _))
  have hpos : ∀ q ∈ K ×ˢ Metric.sphere (0 : E) 1, φ q ≠ 0 := by
    rintro ⟨x, v⟩ ⟨-, hv⟩ h
    have hv0 : v = 0 := (norm_eq_zero (E := TangentSpace I x)).1 h
    simp [hv0] at hv
  obtain ⟨C₁, hC₁⟩ := hS.bddAbove_image hφS
  obtain ⟨C₂, hC₂⟩ := hS.bddAbove_image (hφS.inv₀ hpos)
  refine ⟨max 1 (max C₁ C₂), lt_max_of_lt_left one_pos, fun x hx v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have h0 : ‖(show TangentSpace I x from (0 : E))‖ = 0 := norm_zero (E := TangentSpace I x)
    rw [h0, norm_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : ((x, ‖v‖⁻¹ • v) : M × E) ∈ K ×ˢ Metric.sphere (0 : E) 1 :=
    ⟨hx, by simp [norm_smul, hv'.ne']⟩
  have hscale : φ (x, ‖v‖⁻¹ • v) = ‖v‖⁻¹ * ‖(show TangentSpace I x from v)‖ := by
    have h : ‖(show TangentSpace I x from ‖v‖⁻¹ • v)‖ =
        ‖‖v‖⁻¹‖ * ‖(show TangentSpace I x from v)‖ :=
      norm_smul (β := TangentSpace I x) ‖v‖⁻¹ v
    rwa [norm_inv, norm_norm] at h
  have hu := hC₁ (mem_image_of_mem φ hmem)
  have hl := hC₂ (mem_image_of_mem (fun q ↦ (φ q)⁻¹) hmem)
  -- `v ≠ 0` read as a tangent vector at `x`, the type on which the metric norm lives.
  have hvx : (show TangentSpace I x from v) ≠ 0 := hv
  have hw : 0 < ‖(show TangentSpace I x from v)‖ := norm_pos_iff.2 hvx
  rw [hscale] at hu
  simp only [hscale, mul_inv, inv_inv] at hl
  constructor
  · rw [inv_mul_le_iff₀ hv', mul_comm] at hu
    exact hu.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · rw [mul_inv_le_iff₀ hw] at hl
    exact hl.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
