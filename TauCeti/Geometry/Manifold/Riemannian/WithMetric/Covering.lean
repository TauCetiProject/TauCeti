/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Topology.Covering.Quotient

/-!
# Covering maps on metric copies

The tautological homeomorphisms of `WithMetric` transport covering maps and quotient coverings
to the metric copies. For quotient coverings the group action is transported along the source
homeomorphism at the same time.
-/

public section

open Bundle TauCeti TauCeti.WithMetric
open scoped ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  {n m : ℕ∞ω} {q : M → N}
  (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
  (h : ContMDiffRiemannianMetric J m F (TangentSpace J : N → Type _))

variable {g h} in
/-- The map between metric copies induced by a covering map is a covering map. -/
theorem IsCoveringMap.withMetric (hq : IsCoveringMap q) :
    IsCoveringMap (fun p : WithMetric g ↦ toWithMetric h (q p.ofWithMetric)) := by
  simpa only [Function.comp_def, coe_homeomorph, coe_homeomorph_symm] using
    (hq.comp_homeomorph (homeomorph g)).homeomorph_comp (homeomorph h).symm

variable {g h} in
/-- A quotient covering transports to metric copies with the action transported on the source. -/
theorem IsQuotientCoveringMap.withMetric {G : Type*} [Group G] [MulAction G M]
    (hq : IsQuotientCoveringMap q G) :
    letI := (homeomorph g).toEquiv.mulAction G
    IsQuotientCoveringMap (fun p : WithMetric g ↦ toWithMetric h (q p.ofWithMetric)) G := by
  let := (homeomorph g).toEquiv.mulAction G
  simpa only [Function.comp_def, coe_homeomorph, coe_homeomorph_symm] using
    (hq.comp_homeomorph (homeomorph g)).homeomorph_comp (homeomorph h).symm
