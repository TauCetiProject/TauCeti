/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Topology.Compactness.Compact

/-!
# Bounds for manifold derivatives on compact sets

For a `C¹` map between manifolds with continuous Riemannian metrics, the operator norm of its
derivative is bounded over any compact subset of the source. This supplies the derivative bounds
for hyperbolic sets under conjugacy.
-/

public section

open Bundle ContinuousLinearMap Filter Set
open scoped Manifold Topology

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
