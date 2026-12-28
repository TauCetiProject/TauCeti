/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Length
import TauCeti.Topology.Covering.Convex

/-!
# Distance in Riemannian coverings

Short curves lift with their length preserved. The distance to a point downstairs is the
infimum of distances to its lifts, and the image of an open ball is the open ball of the
same radius about the image of its center. These statements use extended distance, so
they also apply to disconnected manifolds.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 2 and 6.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.IsLocalRiemannianIsometry

section Intrinsic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [BoundarylessManifold I M] {q : M → N}

/-- A Riemannian covering lifts a continuously differentiable path to one of the same length
starting at a specified point of the initial fiber. -/
theorem exists_contMDiffOn_lift_pathELength_eq
    (hq : IsLocalRiemannianIsometry I J q) (hcover : IsCoveringMap q)
    {γ : ℝ → N} {x : M} {a b : ℝ} (hab : a ≤ b) (ha : q x = γ a)
    (hγ : ContMDiffOn 𝓘(ℝ) J 1 γ (Icc a b)) :
    ∃ Γ : ℝ → M, Γ a = x ∧ EqOn (q ∘ Γ) γ (Icc a b) ∧
      ContMDiffOn 𝓘(ℝ) I 1 Γ (Icc a b) ∧
      pathELength I Γ a b = pathELength J γ a b := by
  obtain ⟨Γ, hΓc, hΓa, hΓγ⟩ := hcover.exists_continuousOn_lift_of_convex
    (convex_Icc a b) hγ.continuousOn (left_mem_Icc.mpr hab) ha
  have hΓ := ((hq.isLocalDiffeomorph (n := 1) le_rfl (by simp)).comp_contMDiffOn_iff hΓc).mp
    (hγ.congr hΓγ)
  exact ⟨Γ, hΓa, hΓγ, hΓ,
    (hq.pathELength_comp hΓ).symm.trans (pathELength_congr hΓγ)⟩

/-- A strict bound on distance downstairs is witnessed by a point of the target fiber
inside the open ball of that radius upstairs. -/
theorem exists_riemannianEDist_lt_of_riemannianEDist_lt
    (hq : IsLocalRiemannianIsometry I J q) (hcover : IsCoveringMap q)
    {x : M} {y : N} {r : ℝ≥0∞} (hr : riemannianEDist J (q x) y < r) :
    ∃ z : M, q z = y ∧ riemannianEDist I x z < r := by
  obtain ⟨γ, hγ₀, hγ₁, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  obtain ⟨Γ, hΓ₀, hΓγ, hΓ, hlenΓ⟩ :=
    hq.exists_contMDiffOn_lift_pathELength_eq hcover zero_le_one hγ₀.symm hγ
  exact ⟨Γ 1, (hΓγ (right_mem_Icc.mpr zero_le_one)).trans hγ₁,
    (riemannianEDist_le_pathELength hΓ hΓ₀ rfl zero_le_one).trans_lt (hlenΓ.trans_lt hlen)⟩

/-- Riemannian distance downstairs is the infimum of distances to the lifts of the target.
The infimum is infinite if there are no lifts at finite distance. -/
theorem riemannianEDist_eq_iInf_fiber
    (hq : IsLocalRiemannianIsometry I J q) (hcover : IsCoveringMap q) (x : M) (y : N) :
    riemannianEDist J (q x) y =
      ⨅ z : {z : M // q z = y}, riemannianEDist I x z := by
  symm
  apply iInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · intro z
    simpa only [z.property] using hq.riemannianEDist_le x (z : M)
  · intro _ hr
    obtain ⟨z, hz, hrz⟩ := hq.exists_riemannianEDist_lt_of_riemannianEDist_lt hcover hr
    exact ⟨⟨z, hz⟩, hrz⟩

end Intrinsic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [PseudoEMetricSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [BoundarylessManifold I M] {q : M → N}

/-- A Riemannian covering projects each extended metric ball onto the ball with the
same radius about the image of its center. -/
theorem image_eball_of_isCoveringMap
    [IsRiemannianManifold I M] [IsRiemannianManifold J N]
    (hq : IsLocalRiemannianIsometry I J q) (hcover : IsCoveringMap q) (x : M) (r : ℝ≥0∞) :
    q '' Metric.eball x r = Metric.eball (q x) r := by
  refine Set.SurjOn.image_eq_of_mapsTo ?_ (hq.mapsTo_eball x r)
  intro y hy
  have hr : riemannianEDist J (q x) y < r := by
    simpa only [Metric.mem_eball, IsRiemannianManifold.out (I := J), riemannianEDist_comm] using hy
  obtain ⟨z, hz, hrz⟩ := hq.exists_riemannianEDist_lt_of_riemannianEDist_lt hcover hr
  exact ⟨z, by simpa only [Metric.mem_eball, IsRiemannianManifold.out (I := I),
    riemannianEDist_comm] using hrz, hz⟩

end TauCeti.IsLocalRiemannianIsometry
