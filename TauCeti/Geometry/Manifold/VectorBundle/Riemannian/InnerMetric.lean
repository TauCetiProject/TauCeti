/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The fibre metric of a smooth Riemannian bundle as a bundled metric

The class `IsContMDiffRiemannianBundle` says that the inner products of the fibres of a vector
bundle vary in a `C^n` way, while `Bundle.ContMDiffRiemannianMetric` is a bundled `C^n` family of
positive definite forms. Every Riemannian bundle of class `C^n` arises from a bundled metric
(`TauCeti.exists_contMDiffRiemannianMetric_inner_eq`), so a theorem stated for bundled metrics
applies to it.
-/

public section

open Bundle
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) (n : ℕ∞ω)
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The inner products of the fibres of a `C^n` Riemannian bundle are the values of a bundled `C^n`
Riemannian metric. -/
theorem exists_contMDiffRiemannianMetric_inner_eq [IsContMDiffRiemannianBundle IB n F V] :
    ∃ g : ContMDiffRiemannianMetric IB n F V, ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫_ℝ := by
  obtain ⟨G, hG, hGi⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F)
    (E := V)
  refine ⟨⟨G, fun x v w ↦ ?_, fun x v hv ↦ ?_, fun x ↦ ?_, hG⟩, fun x v w ↦ (hGi x v w).symm⟩
  · rw [← hGi, ← hGi, real_inner_comm]
  · rw [← hGi]
    exact real_inner_self_pos.2 hv
  · refine (NormedSpace.isVonNBounded_ball ℝ (V x) 1).subset fun v hv ↦ ?_
    have hv : G x v v < 1 := hv
    rw [← hGi, real_inner_self_eq_norm_sq] at hv
    exact mem_ball_zero_iff.2 ((sq_lt_one_iff₀ (norm_nonneg v)).1 hv)

end TauCeti
