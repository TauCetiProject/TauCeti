/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound

/-!
# Compactly supported maps are Lipschitz

A continuously differentiable compactly supported map between Riemannian manifolds is
Lipschitz for their intrinsic distances. Its differential is bounded on
its compact support and vanishes on the complement.
-/

public section

open Bundle Filter Set
open scoped Manifold NNReal Topology

/-- A continuously differentiable compactly supported map between Riemannian manifolds is
Lipschitz for their intrinsic distances. -/
theorem ContMDiff.exists_lipschitzWith_of_hasCompactSupport
    {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [PseudoEMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N] [Zero N]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [RiemannianBundle (TangentSpace J : N → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
    [IsRiemannianManifold I M] [IsRiemannianManifold J N] {f : M → N}
    (hf : ContMDiff I J 1 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0, LipschitzWith C f := by
  obtain ⟨C, hC, hbound⟩ := hc.isCompact.exists_pos_bound_norm_mfderiv
    (fun x _ ↦ hf.contMDiffAt (x := x))
  let K : ℝ≥0 := ⟨C, hC.le⟩
  have hK : K ≠ 0 := fun h ↦ hC.ne' (congrArg ((↑) : ℝ≥0 → ℝ) h)
  refine ⟨K, TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le hf hK ?_⟩
  intro x v
  by_cases hx : x ∈ tsupport f
  · exact (mfderiv I J f x).le_of_opNorm_le (hbound x hx) v
  have hN : ∀ᶠ y in 𝓝 x, y ∉ tsupport f := isClosed_closure.isOpen_compl.mem_nhds hx
  have heq : f =ᶠ[𝓝 x] fun _ ↦ (0 : N) := hN.mono fun _ hy ↦
    image_eq_zero_of_notMem_tsupport hy
  simpa [heq.mfderiv_eq, mfderiv_const] using mul_nonneg K.coe_nonneg (norm_nonneg v)
